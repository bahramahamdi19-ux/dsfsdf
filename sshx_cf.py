#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
sshx-cf - a single-file collaborative web terminal over Cloudflare Tunnel.

Run it with no arguments:

    python3 sshx_cf.py

It prints a private https://...trycloudflare.com/t/<token>/ link. Open that
link in any browser. The terminal is a real PTY on this machine, shared by
everyone who has the link. There is no account, no sshx.io server, no ttyd,
no tmux, and no pip install step.

Design goals:
  * direct PTY <-> WebSocket path (no extra terminal proxy in the middle)
  * binary WebSocket frames, TCP_NODELAY, immediate reads/writes
  * local xterm.js assets (downloaded once, then served from this process)
  * automatic WebSocket reconnect with a full terminal snapshot replay
  * process supervision for cloudflared and the shell
  * light keepalive for Colab / Cloud Shell / long-running consoles
  * Cloudflare Quick Tunnel by default; optional named tunnel token

Cloudflare Quick Tunnels normally stay up for many hours while the process
lives. The URL is stable for the lifetime of that cloudflared process. If
cloudflared exits, the quick-tunnel hostname changes; the script prints the new
link. For a permanent hostname, set CLOUDFLARE_TUNNEL_TOKEN and
SSHX_CF_HOSTNAME before running; the link then stays the same across restarts.

Platform limits (Colab's 12h cap, Cloud Shell's own session cap, etc.) cannot
be bypassed. This script does keep the session active and reconnects
aggressively, but it does not pretend to defeat those hard limits.

Security: the link is the password. Anyone with it can type into the shell.
Keep it private. The local HTTP server binds to 127.0.0.1 by default.

The normal command has no arguments. These optional environment variables are
only for special cases:

  SSHX_CF_PORT=8765            fixed local port (default: a free port)
  SSHX_CF_SHELL=/bin/zsh       shell to run (default: $SHELL or bash)
  SSHX_CF_CWD=/content         starting directory (default: current directory)
  SSHX_CF_NO_TUNNEL=1          local-only mode for testing
  SSHX_CF_PROTOCOL=quic        tunnel transport: http2 (default), quic or auto
  SSHX_CF_TOKEN=...            fixed private path token
  CLOUDFLARE_TUNNEL_TOKEN=...  named tunnel token (stable URL)
  SSHX_CF_HOSTNAME=...         hostname routed to the named tunnel

A named tunnel needs its public hostname pointed at the same local port in the
Cloudflare dashboard. Set SSHX_CF_PORT to that port so the two match.
"""

from __future__ import annotations

import asyncio
import base64
import errno
import fcntl
import hashlib
import json
import os
import platform
import pty
import re
import secrets
import shutil
import signal
import socket
import struct
import subprocess
import sys
import termios
import threading
import time
import urllib.parse
import urllib.request
from collections import deque
from dataclasses import dataclass
from pathlib import Path

APP = "sshx-cf"
VERSION = "1.0.0"
XTERM_VERSION = "5.5.0"
FIT_VERSION = "0.10.0"

GUID = "258EAFA5-E914-47DA-95CA-C5AB0DC85B11"
MAX_WS_MESSAGE = 4 * 1024 * 1024
MAX_CLIENT_QUEUE = 8 * 1024 * 1024
TAIL_LIMIT = 2 * 1024 * 1024
WS_PING_INTERVAL = 20.0
WS_STALE_AFTER = 80.0
HEARTBEAT_INTERVAL = 20.0
KEEPALIVE_OSC_INTERVAL = 45.0
VISIBLE_HEARTBEAT_INTERVAL = 300.0

ANSI_RE = re.compile(r"\x1b\[[0-?]*[ -/]*[@-~]")
QUICK_URL_RE = re.compile(r"https://[a-z0-9][a-z0-9-]*\.trycloudflare\.com")
TOKEN_RE = re.compile(r"^[A-Za-z0-9_-]{8,128}$")
HOSTNAME_RE = re.compile(r"^[A-Za-z0-9.-]{1,253}$")

NO_COLOR = os.environ.get("NO_COLOR") is not None
IS_TTY = sys.stdout.isatty()


def paint(code: str, text: str) -> str:
    if not IS_TTY or NO_COLOR:
        return text
    return f"\x1b[{code}m{text}\x1b[0m"


def log(message: str, kind: str = "info") -> None:
    stamp = time.strftime("%H:%M:%S")
    prefix = paint("2", f"[{stamp}]")
    if kind == "error":
        message = paint("31", message)
    elif kind == "warn":
        message = paint("33", message)
    elif kind == "ok":
        message = paint("32", message)
    try:
        print(f"{prefix} {message}", flush=True)
    except (BrokenPipeError, OSError):
        pass


def fmt_duration(seconds: float) -> str:
    seconds = max(0, int(seconds))
    days, rest = divmod(seconds, 86400)
    hours, rest = divmod(rest, 3600)
    minutes, secs = divmod(rest, 60)
    if days:
        return f"{days}d {hours:02d}:{minutes:02d}:{secs:02d}"
    return f"{hours:02d}:{minutes:02d}:{secs:02d}"


def cache_root() -> Path:
    base = os.environ.get("XDG_CACHE_HOME")
    if base:
        root = Path(base).expanduser()
    else:
        try:
            root = Path.home() / ".cache"
        except Exception:
            root = Path("/tmp")
    return root / "sshx-cf"


CACHE = cache_root()
ASSET_DIR = CACHE / f"assets-{XTERM_VERSION}"
BIN_DIR = CACHE / "bin"
SESSION_FILE = CACHE / "session.json"
COLAB_JS_FILE = CACHE / "colab-keepalive.js"


def ensure_cache() -> None:
    for directory in (CACHE, ASSET_DIR, BIN_DIR):
        try:
            directory.mkdir(parents=True, exist_ok=True)
            os.chmod(directory, 0o700)
        except OSError:
            pass


def atomic_write(path: Path, data: bytes, mode: int = 0o600) -> None:
    ensure_cache()
    tmp = path.with_name(path.name + f".{os.getpid()}.tmp")
    try:
        with open(tmp, "wb") as handle:
            handle.write(data)
            handle.flush()
            os.fsync(handle.fileno())
        os.chmod(tmp, mode)
        os.replace(tmp, path)
    finally:
        try:
            tmp.unlink(missing_ok=True)
        except OSError:
            pass


def atomic_write_text(path: Path, text: str, mode: int = 0o600) -> None:
    atomic_write(path, text.encode("utf-8"), mode=mode)


# --------------------------------------------------------------------------- #
# frontend assets
# --------------------------------------------------------------------------- #

ASSET_SPECS: dict[str, dict] = {
    "xterm.js": {
        "type": "application/javascript; charset=utf-8",
        "min": 100_000,
        "urls": [
            f"https://cdn.jsdelivr.net/npm/@xterm/xterm@{XTERM_VERSION}/lib/xterm.js",
            f"https://unpkg.com/@xterm/xterm@{XTERM_VERSION}/lib/xterm.js",
            f"https://fastly.jsdelivr.net/npm/@xterm/xterm@{XTERM_VERSION}/lib/xterm.js",
        ],
    },
    "xterm.css": {
        "type": "text/css; charset=utf-8",
        "min": 1_000,
        "urls": [
            f"https://cdn.jsdelivr.net/npm/@xterm/xterm@{XTERM_VERSION}/css/xterm.css",
            f"https://unpkg.com/@xterm/xterm@{XTERM_VERSION}/css/xterm.css",
            f"https://fastly.jsdelivr.net/npm/@xterm/xterm@{XTERM_VERSION}/css/xterm.css",
        ],
    },
    "addon-fit.js": {
        "type": "application/javascript; charset=utf-8",
        "min": 500,
        "urls": [
            f"https://cdn.jsdelivr.net/npm/@xterm/addon-fit@{FIT_VERSION}/lib/addon-fit.js",
            f"https://unpkg.com/@xterm/addon-fit@{FIT_VERSION}/lib/addon-fit.js",
            f"https://fastly.jsdelivr.net/npm/@xterm/addon-fit@{FIT_VERSION}/lib/addon-fit.js",
        ],
    },
}


def fetch_bytes(url: str, timeout: float = 30.0, limit: int = 12_000_000) -> bytes:
    request = urllib.request.Request(
        url,
        headers={
            "User-Agent": f"{APP}/{VERSION}",
            "Accept": "*/*",
        },
    )
    with urllib.request.urlopen(request, timeout=timeout) as response:
        data = response.read(limit + 1)
    if len(data) > limit:
        raise ValueError(f"response too large from {url}")
    if not data:
        raise ValueError(f"empty response from {url}")
    return data


class Assets:
    """Download each frontend asset once, then keep it in memory for serving."""

    def __init__(self) -> None:
        self.data: dict[str, bytes] = {}
        self.fallback: dict[str, str] = {}
        self._prepare()

    def _prepare(self) -> None:
        ensure_cache()
        downloaded = 0
        missing = 0
        for name, spec in ASSET_SPECS.items():
            self.fallback[name] = spec["urls"][0]
            path = ASSET_DIR / name
            data: bytes | None = None
            try:
                if path.exists() and path.stat().st_size >= spec["min"]:
                    data = path.read_bytes()
            except OSError:
                data = None

            if data is None:
                for url in spec["urls"]:
                    try:
                        candidate = fetch_bytes(url)
                        if len(candidate) < spec["min"]:
                            continue
                        data = candidate
                        atomic_write(path, data, mode=0o600)
                        downloaded += 1
                        break
                    except Exception:
                        continue

            if data is not None:
                self.data[name] = data
            else:
                missing += 1
                log(f"frontend asset unavailable ({name}); browser will use the CDN", "warn")

        if downloaded:
            log(f"frontend assets cached in {ASSET_DIR}")
        if missing == len(ASSET_SPECS):
            log("all local frontend assets are missing; the page needs CDN access", "warn")

    def get(self, name: str) -> bytes | None:
        return self.data.get(name)


# --------------------------------------------------------------------------- #
# cloudflared discovery / download
# --------------------------------------------------------------------------- #

def cloudflared_arch() -> str | None:
    machine = platform.machine().lower()
    if machine in ("x86_64", "amd64"):
        return "amd64"
    if machine in ("aarch64", "arm64"):
        return "arm64"
    if machine.startswith("armv7") or machine.startswith("armv6"):
        return "arm"
    return None


def binary_works(path: str) -> bool:
    try:
        result = subprocess.run(
            [path, "--version"],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            timeout=12,
            check=False,
        )
        return result.returncode == 0
    except (OSError, subprocess.SubprocessError):
        return False


def download_file(url: str, target: Path, label: str) -> None:
    ensure_cache()
    target.parent.mkdir(parents=True, exist_ok=True)
    part = target.with_name(target.name + ".part")
    request = urllib.request.Request(
        url,
        headers={"User-Agent": f"{APP}/{VERSION}"},
    )
    log(f"downloading {label} ...")
    try:
        with urllib.request.urlopen(request, timeout=30) as response:
            total = 0
            try:
                total = int(response.headers.get("Content-Length") or 0)
            except Exception:
                total = 0
            received = 0
            with open(part, "wb") as handle:
                while True:
                    chunk = response.read(256 * 1024)
                    if not chunk:
                        break
                    received += len(chunk)
                    if received > 200 * 1024 * 1024:
                        raise ValueError("download too large")
                    handle.write(chunk)
                handle.flush()
                os.fsync(handle.fileno())
        if received < 1_000_000:
            raise ValueError(f"download too small ({received} bytes)")
        os.chmod(part, 0o700)
        os.replace(part, target)
        if total:
            log(f"{label} downloaded ({received // (1024 * 1024)} MB)")
        else:
            log(f"{label} downloaded")
    except Exception as exc:
        try:
            part.unlink(missing_ok=True)
        except OSError:
            pass
        raise RuntimeError(f"could not download {label}: {exc}") from exc


def find_cloudflared(explicit: str | None) -> str | None:
    candidates: list[str] = []
    if explicit:
        candidates.append(explicit)
    env_path = os.environ.get("CLOUDFLARED")
    if env_path:
        candidates.append(env_path)
    found = shutil.which("cloudflared")
    if found:
        candidates.append(found)
    cached = BIN_DIR / "cloudflared"
    if cached.exists():
        candidates.append(str(cached))

    for candidate in candidates:
        path = shutil.which(candidate) or candidate
        if path and os.path.isfile(path) and os.access(path, os.X_OK):
            if binary_works(path):
                return path
    return None


def ensure_cloudflared(explicit: str | None) -> str:
    found = find_cloudflared(explicit)
    if found:
        return found

    if platform.system() != "Linux":
        raise RuntimeError("cloudflared auto-install supports Linux only; install it manually")

    arch = cloudflared_arch()
    if not arch:
        raise RuntimeError(f"unsupported CPU architecture: {platform.machine()}")

    target = BIN_DIR / "cloudflared"
    url = (
        "https://github.com/cloudflare/cloudflared/releases/latest/download/"
        f"cloudflared-linux-{arch}"
    )
    download_file(url, target, f"cloudflared ({arch})")
    if not binary_works(str(target)):
        try:
            target.unlink(missing_ok=True)
        except OSError:
            pass
        raise RuntimeError("downloaded cloudflared does not run on this machine")
    return str(target)


# --------------------------------------------------------------------------- #
# terminal state
# --------------------------------------------------------------------------- #

class TailBuffer:
    """A bounded byte buffer containing recent terminal output."""

    def __init__(self, limit: int = TAIL_LIMIT) -> None:
        self.limit = limit
        self.chunks: deque[bytes] = deque()
        self.size = 0

    def add(self, data: bytes) -> None:
        if not data:
            return
        if len(data) >= self.limit:
            data = data[-self.limit :]
            self.chunks.clear()
            self.size = 0
        self.chunks.append(data)
        self.size += len(data)
        while self.size > self.limit and self.chunks:
            old = self.chunks.popleft()
            self.size -= len(old)

    def snapshot(self) -> bytes:
        if not self.chunks:
            return b""
        return b"".join(self.chunks)


class Terminal:
    """A long-lived PTY running an interactive shell."""

    def __init__(
        self,
        shell: str,
        cwd: str,
        env: dict[str, str],
        on_data,
        on_exit,
    ) -> None:
        self.shell = shell
        self.cwd = cwd
        self.env = env
        self.on_data = on_data
        self.on_exit = on_exit

        self.loop: asyncio.AbstractEventLoop | None = None
        self.master = -1
        self.pid = -1
        self.cols = 120
        self.rows = 36
        self.started_at = 0.0
        self.restart_delay = 0.4
        self.reader_active = False
        self.writer_active = False
        self.pending = bytearray()
        self.stopping = False
        self.watcher: asyncio.Task | None = None
        self.restart_task: asyncio.Task | None = None

    @property
    def alive(self) -> bool:
        return self.pid > 0 and self.master >= 0

    def start(self, loop: asyncio.AbstractEventLoop) -> None:
        if self.stopping or self.pid > 0:
            return
        self.loop = loop
        pid, master = pty.fork()
        if pid == 0:
            # Child: pty.fork() has already created the session and controlling
            # terminal. Reset inherited Python signal state, then become a shell.
            try:
                try:
                    os.chdir(self.cwd)
                except OSError:
                    try:
                        os.chdir(os.path.expanduser("~"))
                    except OSError:
                        os.chdir("/")
                for sig in (
                    signal.SIGINT,
                    signal.SIGTERM,
                    signal.SIGHUP,
                    signal.SIGPIPE,
                    signal.SIGQUIT,
                    signal.SIGTSTP,
                    signal.SIGTTIN,
                    signal.SIGTTOU,
                    signal.SIGCHLD,
                    signal.SIGWINCH,
                ):
                    try:
                        signal.signal(sig, signal.SIG_DFL)
                    except (OSError, ValueError):
                        pass
                try:
                    signal.set_wakeup_fd(-1)
                except (OSError, ValueError):
                    pass
                os.execvpe(self.shell, [self.shell, "-i"], self.env)
            except BaseException as exc:  # noqa: BLE001 - the child must not unwind
                try:
                    message = f"{APP}: cannot start {self.shell}: {exc}\r\n"
                    os.write(2, message.encode("utf-8", "replace"))
                except OSError:
                    pass
                os._exit(127)

        self.pid = pid
        self.master = master
        self.started_at = time.monotonic()
        self.pending.clear()
        try:
            os.set_blocking(master, False)
        except OSError:
            pass
        self._apply_winsize()
        try:
            loop.add_reader(master, self._on_readable)
            self.reader_active = True
        except (OSError, ValueError) as exc:
            log(f"cannot monitor PTY: {exc}", "error")
        if self.watcher is None or self.watcher.done():
            self.watcher = loop.create_task(self._watch_loop())
        log(f"shell started (pid {pid})")

    def _apply_winsize(self) -> None:
        if self.master < 0:
            return
        try:
            size = struct.pack("HHHH", self.rows, self.cols, 0, 0)
            fcntl.ioctl(self.master, termios.TIOCSWINSZ, size)
        except (OSError, ValueError):
            pass

    def _on_readable(self) -> None:
        if self.master < 0:
            return
        try:
            data = os.read(self.master, 65536)
        except BlockingIOError:
            return
        except OSError as exc:
            if exc.errno in (errno.EIO, errno.EBADF):
                self._check_child()
                if self.master >= 0 and self.pid > 0:
                    # The slave side is gone. Let the child die and the watcher
                    # restart it; remove the reader so we do not spin.
                    try:
                        self.loop.remove_reader(self.master)  # type: ignore[union-attr]
                        self.reader_active = False
                    except (OSError, ValueError):
                        pass
                    try:
                        os.kill(self.pid, signal.SIGHUP)
                    except OSError:
                        pass
                return
            log(f"PTY read error: {exc}", "warn")
            return
        if not data:
            self._check_child()
            return
        try:
            self.on_data(data)
        except Exception as exc:  # noqa: BLE001 - a client error must not kill the PTY
            log(f"output broadcast error: {exc}", "warn")

    def _check_child(self) -> None:
        if self.pid <= 0:
            return
        pid = self.pid
        try:
            reaped, status = os.waitpid(pid, os.WNOHANG)
        except ChildProcessError:
            reaped, status = pid, 0
        except OSError:
            return
        if reaped:
            self._finish(pid, status)

    async def _watch_loop(self) -> None:
        try:
            while not self.stopping:
                await asyncio.sleep(0.5)
                self._check_child()
        except asyncio.CancelledError:
            raise
        except Exception as exc:  # noqa: BLE001
            log(f"PTY watcher error: {exc}", "warn")

    def _finish(self, pid: int, status: int, note: str = "") -> None:
        if self.pid != pid:
            return
        if self.reader_active and self.loop:
            try:
                self.loop.remove_reader(self.master)
            except (OSError, ValueError):
                pass
        self.reader_active = False
        if self.writer_active and self.loop:
            try:
                self.loop.remove_writer(self.master)
            except (OSError, ValueError):
                pass
        self.writer_active = False
        if self.master >= 0:
            try:
                os.close(self.master)
            except OSError:
                pass
        self.master = -1
        self.pid = -1
        self.pending.clear()

        if os.WIFEXITED(status):
            description = f" (exit {os.WEXITSTATUS(status)})"
        elif os.WIFSIGNALED(status):
            description = f" (signal {os.WTERMSIG(status)})"
        else:
            description = note

        try:
            if os.getpgid(pid) != os.getpgrp():
                os.killpg(pid, signal.SIGKILL)
        except (OSError, ProcessLookupError):
            pass

        try:
            self.on_exit(description)
        except Exception as exc:  # noqa: BLE001
            log(f"exit notification error: {exc}", "warn")

        if self.stopping:
            return

        lived = time.monotonic() - self.started_at
        if lived > 15:
            self.restart_delay = 0.4
        else:
            self.restart_delay = min(8.0, max(0.4, self.restart_delay * 1.7))

        if self.loop:
            self.restart_task = self.loop.create_task(
                self._restart_after(self.restart_delay)
            )

    async def _restart_after(self, delay: float) -> None:
        try:
            await asyncio.sleep(delay)
            if self.stopping:
                return
            try:
                self.start(self.loop)  # type: ignore[arg-type]
            except Exception as exc:  # noqa: BLE001
                log(f"shell restart failed: {exc}", "error")
                if not self.stopping and self.loop:
                    self.restart_task = self.loop.create_task(
                        self._restart_after(5.0)
                    )
        except asyncio.CancelledError:
            raise

    def write(self, data: bytes) -> None:
        if not data or self.master < 0 or self.pid <= 0:
            return
        if len(self.pending) + len(data) > 8 * 1024 * 1024:
            log("input burst too large; dropping extra bytes", "warn")
            return
        self.pending.extend(data)
        self._flush()

    def _flush(self) -> None:
        if self.master < 0:
            self.pending.clear()
            return
        while self.pending:
            try:
                written = os.write(self.master, self.pending)
            except BlockingIOError:
                if self.loop and not self.writer_active:
                    try:
                        self.loop.add_writer(self.master, self._flush)
                        self.writer_active = True
                    except (OSError, ValueError):
                        pass
                return
            except OSError as exc:
                if exc.errno in (errno.EIO, errno.EBADF):
                    self._check_child()
                else:
                    log(f"PTY write error: {exc}", "warn")
                self.pending.clear()
                return
            if written <= 0:
                return
            del self.pending[:written]
        if self.writer_active and self.loop:
            try:
                self.loop.remove_writer(self.master)
            except (OSError, ValueError):
                pass
            self.writer_active = False

    def resize(self, cols: int, rows: int) -> None:
        cols = max(2, min(500, int(cols)))
        rows = max(2, min(300, int(rows)))
        if cols == self.cols and rows == self.rows:
            return
        self.cols = cols
        self.rows = rows
        self._apply_winsize()

    def stop(self) -> None:
        self.stopping = True
        for task in (self.restart_task, self.watcher):
            if task and not task.done():
                task.cancel()
        if self.loop and self.master >= 0:
            if self.reader_active:
                try:
                    self.loop.remove_reader(self.master)
                except (OSError, ValueError):
                    pass
            if self.writer_active:
                try:
                    self.loop.remove_writer(self.master)
                except (OSError, ValueError):
                    pass
        self.reader_active = False
        self.writer_active = False
        pid = self.pid
        if self.master >= 0:
            try:
                os.close(self.master)
            except OSError:
                pass
        self.master = -1
        self.pid = -1
        self.pending.clear()
        if pid > 0:
            try:
                if os.getpgid(pid) != os.getpgrp():
                    os.killpg(pid, signal.SIGTERM)
            except OSError:
                pass
            try:
                os.killpg(pid, signal.SIGKILL)
            except OSError:
                pass
            try:
                os.waitpid(pid, os.WNOHANG)
            except OSError:
                pass


# --------------------------------------------------------------------------- #
# WebSocket protocol
# --------------------------------------------------------------------------- #

OP_CONT = 0x0
OP_TEXT = 0x1
OP_BINARY = 0x2
OP_CLOSE = 0x8
OP_PING = 0x9
OP_PONG = 0xA


class ProtocolError(Exception):
    def __init__(self, code: int, message: str) -> None:
        super().__init__(message)
        self.code = code


def encode_frame(opcode: int, payload: bytes) -> bytes:
    length = len(payload)
    first = 0x80 | (opcode & 0x0F)
    if length < 126:
        header = bytes((first, length))
    elif length < 65536:
        header = bytes((first, 126)) + struct.pack("!H", length)
    else:
        header = bytes((first, 127)) + struct.pack("!Q", length)
    return header + payload


def websocket_accept(key: str) -> str:
    digest = hashlib.sha1((key + GUID).encode("ascii")).digest()
    return base64.b64encode(digest).decode("ascii")


class WSClient:
    def __init__(
        self,
        reader: asyncio.StreamReader,
        writer: asyncio.StreamWriter,
        hub: "Hub",
    ) -> None:
        self.reader = reader
        self.writer = writer
        self.hub = hub
        self.queue: asyncio.Queue[tuple[int, bytes, int] | None] = asyncio.Queue()
        self.queued_bytes = 0
        self.write_lock = asyncio.Lock()
        self.writer_task: asyncio.Task | None = None
        self.closed = False
        self.closing = False
        self.removed = False
        self.last_rx = time.monotonic()

    # ---- queue / writing ---------------------------------------------------

    def start_writer(self) -> None:
        if self.writer_task is None:
            self.writer_task = asyncio.create_task(self._writer_loop())

    def enqueue_data(self, data: bytes) -> None:
        if not data or self.closed or self.closing:
            return
        view = memoryview(data)
        for offset in range(0, len(view), 65536):
            self.enqueue(OP_BINARY, bytes(view[offset : offset + 65536]))

    def enqueue_text(self, data: bytes) -> None:
        if data:
            self.enqueue(OP_TEXT, data)

    def enqueue(self, opcode: int, payload: bytes) -> None:
        if self.closed or self.closing:
            return
        size = len(payload)
        if self.queued_bytes + size > MAX_CLIENT_QUEUE:
            if not self.closing:
                self.closing = True
                asyncio.create_task(
                    self._shutdown(1009, "client is too slow to keep up")
                )
            return
        self.queue.put_nowait((opcode, payload, size))
        self.queued_bytes += size

    async def _writer_loop(self) -> None:
        try:
            while True:
                item = await self.queue.get()
                if item is None:
                    return
                opcode, payload, size = item
                self.queued_bytes = max(0, self.queued_bytes - size)
                if self.closing or self.closed:
                    return
                await self._write_frame(opcode, payload)
        except asyncio.CancelledError:
            raise
        except Exception:
            await self.close(1011, "write failed")

    async def _write_frame(self, opcode: int, payload: bytes, timeout: float = 10.0) -> None:
        if self.closed:
            return
        async with self.write_lock:
            if self.closed:
                return
            self.writer.write(encode_frame(opcode, payload))
            await asyncio.wait_for(self.writer.drain(), timeout)

    async def send_control(self, opcode: int, payload: bytes) -> None:
        if self.closed or self.closing:
            return
        try:
            await asyncio.wait_for(self._write_frame(opcode, payload), 5.0)
        except Exception:
            await self.close(1011, "control write failed")

    # ---- lifecycle ---------------------------------------------------------

    async def close(self, code: int = 1000, reason: str = "") -> None:
        if self.closed:
            return
        if self.closing:
            # Another path is already closing us; wait briefly for it.
            for _ in range(20):
                if self.closed:
                    return
                await asyncio.sleep(0.02)
            return
        self.closing = True
        await self._shutdown(code, reason)

    async def _shutdown(self, code: int, reason: str) -> None:
        if not self.removed:
            self.removed = True
            try:
                self.hub.remove(self)
            except Exception:
                pass

        payload = struct.pack("!H", code) + reason.encode("utf-8")[:123]
        try:
            await asyncio.wait_for(self._write_frame(OP_CLOSE, payload), 2.0)
        except Exception:
            pass
        self.closed = True

        task = self.writer_task
        if task and task is not asyncio.current_task() and not task.done():
            task.cancel()
            try:
                await task
            except (asyncio.CancelledError, Exception):
                pass
        self.queue.put_nowait(None)
        try:
            self.writer.close()
            await asyncio.wait_for(self.writer.wait_closed(), 2.0)
        except Exception:
            pass

    async def run(self) -> None:
        self.start_writer()
        self.hub.add(self)
        frag_op: int | None = None
        frag = bytearray()
        try:
            while not self.closed:
                fin, opcode, payload = await self._read_frame()
                self.last_rx = time.monotonic()
                if opcode == OP_CLOSE:
                    break
                if opcode == OP_PING:
                    await self.send_control(OP_PONG, payload)
                    continue
                if opcode == OP_PONG:
                    continue
                if opcode in (OP_TEXT, OP_BINARY):
                    if frag_op is not None:
                        raise ProtocolError(1002, "unexpected new data frame")
                    if fin:
                        await self._handle_message(opcode, payload)
                    else:
                        frag_op = opcode
                        frag = bytearray(payload)
                    continue
                if opcode == OP_CONT:
                    if frag_op is None:
                        raise ProtocolError(1002, "unexpected continuation frame")
                    if len(frag) + len(payload) > MAX_WS_MESSAGE:
                        raise ProtocolError(1009, "message too large")
                    frag.extend(payload)
                    if fin:
                        await self._handle_message(frag_op, bytes(frag))
                        frag_op = None
                        frag = bytearray()
                    continue
                raise ProtocolError(1002, f"unsupported opcode {opcode}")
        except asyncio.IncompleteReadError:
            pass
        except (ConnectionResetError, BrokenPipeError, OSError):
            pass
        except ProtocolError as exc:
            await self.close(exc.code, str(exc))
        except asyncio.CancelledError:
            raise
        except Exception as exc:  # noqa: BLE001
            log(f"websocket error: {exc}", "warn")
            await self.close(1011, "internal error")
        finally:
            await self.close()

    async def _read_frame(self) -> tuple[bool, int, bytes]:
        first, second = await self.reader.readexactly(2)
        fin = bool(first & 0x80)
        rsv = first & 0x70
        opcode = first & 0x0F
        if rsv:
            raise ProtocolError(1002, "reserved bits are not supported")
        masked = bool(second & 0x80)
        length = second & 0x7F
        if length == 126:
            (length,) = struct.unpack("!H", await self.reader.readexactly(2))
        elif length == 127:
            (length,) = struct.unpack("!Q", await self.reader.readexactly(8))
            if length & (1 << 63):
                raise ProtocolError(1002, "invalid frame length")
        if length > MAX_WS_MESSAGE:
            raise ProtocolError(1009, "frame too large")
        if not masked:
            raise ProtocolError(1002, "client frames must be masked")
        if opcode >= 0x8 and length > 125:
            raise ProtocolError(1002, "control frame too large")
        mask = await self.reader.readexactly(4)
        payload = bytearray(await self.reader.readexactly(length))
        for index in range(length):
            payload[index] ^= mask[index & 3]
        return fin, opcode, bytes(payload)

    async def _handle_message(self, opcode: int, payload: bytes) -> None:
        if opcode == OP_BINARY:
            self.hub.terminal.write(payload)
            return

        try:
            text = payload.decode("utf-8")
        except UnicodeDecodeError:
            raise ProtocolError(1007, "invalid UTF-8")
        try:
            message = json.loads(text)
        except Exception:
            self.hub.terminal.write(payload)
            return
        if not isinstance(message, dict):
            self.hub.terminal.write(payload)
            return

        kind = message.get("t")
        if kind == "ping":
            response = json.dumps(
                {"t": "pong", "ts": message.get("ts")},
                separators=(",", ":"),
            ).encode("utf-8")
            await self.send_control(OP_TEXT, response)
            return
        if kind == "resize":
            try:
                cols = int(message.get("cols", 120))
                rows = int(message.get("rows", 36))
            except (TypeError, ValueError):
                return
            self.hub.terminal.resize(cols, rows)
            return
        if kind == "nop":
            return
        # Unknown JSON control messages are ignored, not typed into the shell.


# --------------------------------------------------------------------------- #
# shared terminal hub
# --------------------------------------------------------------------------- #

class Hub:
    def __init__(self, terminal: Terminal) -> None:
        self.terminal = terminal
        self.tail = TailBuffer(TAIL_LIMIT)
        self.clients: set[WSClient] = set()

    @property
    def viewer_count(self) -> int:
        return len(self.clients)

    def on_data(self, data: bytes) -> None:
        self.tail.add(data)
        if not self.clients:
            return
        for client in tuple(self.clients):
            client.enqueue_data(data)

    def system_message(self, text: str) -> None:
        payload = text.encode("utf-8", "replace")
        self.tail.add(payload)
        for client in tuple(self.clients):
            client.enqueue_data(payload)

    def on_exit(self, description: str) -> None:
        self.system_message(
            f"\r\n\x1b[33m[{APP}] shell exited{description}; restarting...\x1b[0m\r\n"
        )

    def add(self, client: WSClient) -> None:
        snapshot = self.tail.snapshot()
        self.clients.add(client)
        client.start_writer()
        hello = json.dumps(
            {
                "t": "hello",
                "viewers": len(self.clients),
                "cols": self.terminal.cols,
                "rows": self.terminal.rows,
            },
            separators=(",", ":"),
        ).encode("utf-8")
        client.enqueue_text(hello)
        if snapshot:
            client.enqueue_data(snapshot)
        self.broadcast_json({"t": "viewers", "n": len(self.clients)})
        if len(self.clients) == 1:
            log("viewer connected (1 viewer)", "ok")
        elif len(self.clients) <= 4:
            log(f"viewer connected ({len(self.clients)} viewers)")

    def remove(self, client: WSClient) -> None:
        self.clients.discard(client)
        self.broadcast_json({"t": "viewers", "n": len(self.clients)})
        if not self.clients:
            log("last viewer disconnected; shell keeps running")
        elif len(self.clients) <= 4:
            label = "viewer" if len(self.clients) == 1 else "viewers"
            log(f"viewer disconnected ({len(self.clients)} {label})")

    def broadcast_json(self, message: dict) -> None:
        if not self.clients:
            return
        payload = json.dumps(message, separators=(",", ":")).encode("utf-8")
        for client in tuple(self.clients):
            client.enqueue_text(payload)

    async def heartbeat_loop(self, stop: asyncio.Event) -> None:
        try:
            while not stop.is_set():
                try:
                    await asyncio.wait_for(stop.wait(), timeout=WS_PING_INTERVAL)
                    break
                except asyncio.TimeoutError:
                    pass
                self.broadcast_json({"t": "hb"})
                now = time.monotonic()
                for client in tuple(self.clients):
                    try:
                        await client.send_control(OP_PING, b"")
                    except Exception:
                        pass
                    if now - client.last_rx > WS_STALE_AFTER:
                        await client.close(1001, "heartbeat timeout")
        except asyncio.CancelledError:
            raise
        except Exception as exc:  # noqa: BLE001
            log(f"heartbeat loop error: {exc}", "warn")

    async def close_all(self) -> None:
        clients = list(self.clients)
        if not clients:
            return
        await asyncio.gather(
            *(client.close(1001, "server shutting down") for client in clients),
            return_exceptions=True,
        )


# --------------------------------------------------------------------------- #
# HTTP + WebSocket server
# --------------------------------------------------------------------------- #

STATUS_TEXT = {
    200: "OK",
    204: "No Content",
    302: "Found",
    400: "Bad Request",
    403: "Forbidden",
    404: "Not Found",
    426: "Upgrade Required",
    431: "Request Header Fields Too Large",
    500: "Internal Server Error",
    502: "Bad Gateway",
}


class WebServer:
    def __init__(
        self,
        hub: Hub,
        token: str,
        assets: Assets,
        host: str,
    ) -> None:
        self.hub = hub
        self.token = token
        self.assets = assets
        self.host = host
        self.server: asyncio.AbstractServer | None = None
        self.port = 0
        self.html = HTML.encode("utf-8")
        self.prefix = f"/t/{token}"
        self._last_error = 0.0

    async def start(self) -> None:
        self.server = await asyncio.start_server(
            self._handle_client,
            host=self.host,
            port=0 if self.port == 0 else self.port,
            limit=65536,
            backlog=128,
            reuse_address=True,
        )
        sockets = self.server.sockets or []
        if not sockets:
            raise RuntimeError("server did not bind a socket")
        self.port = int(sockets[0].getsockname()[1])

    async def close(self) -> None:
        if self.server:
            self.server.close()
            try:
                await self.server.wait_closed()
            except Exception:
                pass

    async def _handle_client(
        self,
        reader: asyncio.StreamReader,
        writer: asyncio.StreamWriter,
    ) -> None:
        sock = writer.get_extra_info("socket")
        if sock is not None:
            try:
                sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
            except OSError:
                pass

        try:
            raw = await asyncio.wait_for(reader.readuntil(b"\r\n\r\n"), 15.0)
        except asyncio.TimeoutError:
            self._close_writer(writer)
            return
        except asyncio.LimitOverrunError:
            await self._send_simple(writer, 431, "Request header too large\n")
            return
        except (asyncio.IncompleteReadError, ConnectionResetError, OSError):
            self._close_writer(writer)
            return

        try:
            method, target, _version = raw.split(b"\r\n", 1)[0].decode(
                "latin-1"
            ).split(" ", 2)
        except ValueError:
            await self._send_simple(writer, 400, "Bad request\n")
            return

        headers: dict[str, str] = {}
        for line in raw.split(b"\r\n")[1:]:
            if not line:
                continue
            name, separator, value = line.decode("latin-1").partition(":")
            if not separator:
                continue
            key = name.strip().lower()
            headers[key] = value.strip()

        parsed = urllib.parse.urlsplit(target)
        path = urllib.parse.unquote(parsed.path or "/")
        method = method.upper()
        head_only = method == "HEAD"

        if method not in ("GET", "HEAD"):
            await self._send_simple(writer, 400, "GET required\n")
            return

        if path == "/healthz":
            await self._send_response(
                writer,
                200,
                "text/plain; charset=utf-8",
                b"ok\n",
                cache="no-store",
                head_only=head_only,
            )
            return

        if path == "/":
            await self._send_simple(
                writer,
                404,
                "Not found. Use the private link printed by the script.\n",
                head_only=head_only,
            )
            return

        if path == self.prefix:
            await self._send_redirect(writer, self.prefix + "/")
            return

        if path.startswith(self.prefix + "/assets/"):
            name = path[len(self.prefix + "/assets/") :]
            if name not in ASSET_SPECS:
                await self._send_simple(writer, 404, "Asset not found\n", head_only=head_only)
                return
            data = self.assets.get(name)
            if data is not None:
                await self._send_response(
                    writer,
                    200,
                    ASSET_SPECS[name]["type"],
                    data,
                    cache="public, max-age=31536000, immutable",
                    head_only=head_only,
                )
                return
            await self._send_redirect(writer, self.assets.fallback[name])
            return

        if path == self.prefix + "/ws":
            if headers.get("upgrade", "").lower() != "websocket":
                await self._send_simple(writer, 426, "WebSocket upgrade required\n")
                return
            origin = headers.get("origin")
            if origin:
                try:
                    if urllib.parse.urlsplit(origin).netloc.lower() != headers.get(
                        "host", ""
                    ).lower():
                        await self._send_simple(writer, 403, "Origin mismatch\n")
                        return
                except Exception:
                    await self._send_simple(writer, 403, "Bad origin\n")
                    return
            key = headers.get("sec-websocket-key", "")
            if not key or headers.get("sec-websocket-version") != "13":
                await self._send_simple(writer, 400, "Bad WebSocket handshake\n")
                return
            response = (
                "HTTP/1.1 101 Switching Protocols\r\n"
                "Upgrade: websocket\r\n"
                "Connection: Upgrade\r\n"
                f"Sec-WebSocket-Accept: {websocket_accept(key)}\r\n"
                f"Server: {APP}/{VERSION}\r\n"
                "\r\n"
            ).encode("ascii")
            writer.write(response)
            await writer.drain()
            client = WSClient(reader, writer, self.hub)
            await client.run()
            return

        if path == self.prefix + "/":
            await self._send_response(
                writer,
                200,
                "text/html; charset=utf-8",
                self.html,
                cache="no-store",
                head_only=head_only,
            )
            return

        await self._send_simple(writer, 404, "Not found\n", head_only=head_only)

    @staticmethod
    def _close_writer(writer: asyncio.StreamWriter) -> None:
        try:
            writer.close()
        except Exception:
            pass

    async def _send_redirect(self, writer: asyncio.StreamWriter, location: str) -> None:
        body = b""
        head = (
            "HTTP/1.1 302 Found\r\n"
            f"Location: {location}\r\n"
            f"Content-Length: {len(body)}\r\n"
            "Cache-Control: no-store\r\n"
            "Connection: close\r\n"
            "\r\n"
        ).encode("latin-1")
        writer.write(head)
        await writer.drain()
        try:
            writer.close()
            await asyncio.wait_for(writer.wait_closed(), 2.0)
        except Exception:
            pass

    async def _send_simple(
        self,
        writer: asyncio.StreamWriter,
        status: int,
        text: str,
        head_only: bool = False,
    ) -> None:
        await self._send_response(
            writer,
            status,
            "text/plain; charset=utf-8",
            text.encode("utf-8"),
            cache="no-store",
            head_only=head_only,
        )

    async def _send_response(
        self,
        writer: asyncio.StreamWriter,
        status: int,
        content_type: str,
        body: bytes,
        cache: str,
        head_only: bool = False,
    ) -> None:
        reason = STATUS_TEXT.get(status, "OK")
        header = (
            f"HTTP/1.1 {status} {reason}\r\n"
            f"Content-Type: {content_type}\r\n"
            f"Content-Length: {len(body)}\r\n"
            f"Cache-Control: {cache}\r\n"
            "X-Content-Type-Options: nosniff\r\n"
            "Referrer-Policy: no-referrer\r\n"
            "X-Frame-Options: DENY\r\n"
            f"Server: {APP}/{VERSION}\r\n"
            "Connection: close\r\n"
            "\r\n"
        ).encode("latin-1")
        try:
            writer.write(header)
            if not head_only and body:
                writer.write(body)
            await writer.drain()
        except (ConnectionResetError, BrokenPipeError, OSError):
            pass
        finally:
            try:
                writer.close()
                await asyncio.wait_for(writer.wait_closed(), 2.0)
            except Exception:
                pass


# --------------------------------------------------------------------------- #
# session state / banners
# --------------------------------------------------------------------------- #

class SessionState:
    def __init__(self, token: str, mode: str) -> None:
        self.token = token
        self.mode = mode
        self.started = time.time()
        self.local_url = ""
        self.public_url: str | None = None
        self.had_public = False
        self.status = "starting" if mode == "cloudflare" else "local"
        self.tunnel_restarts = 0
        self.stopped = False

    def write(self) -> None:
        data = {
            "app": APP,
            "version": VERSION,
            "pid": os.getpid(),
            "mode": self.mode,
            "status": "stopped" if self.stopped else self.status,
            "started": time.strftime("%Y-%m-%d %H:%M:%S", time.localtime(self.started)),
            "local_url": self.local_url,
            "public_url": self.public_url,
            "token": self.token,
            "cwd": safe_getcwd(),
            "shell": os.environ.get("SHELL", "/bin/bash"),
        }
        try:
            atomic_write_text(SESSION_FILE, json.dumps(data, indent=2) + "\n")
        except OSError:
            pass

    def set_public(self, url: str) -> None:
        if self.public_url == url:
            if self.status != "live":
                self.status = "live"
                self.write()
            return
        is_new = self.had_public
        self.public_url = url
        self.had_public = True
        self.status = "live"
        self.write()
        self._banner(is_new=is_new)

    def clear_public(self, reason: str = "") -> None:
        if not self.public_url:
            return
        self.public_url = None
        self.status = "retrying"
        self.write()
        suffix = f" ({reason})" if reason else ""
        log(f"tunnel lost{suffix}; waiting for a new link ...", "warn")

    def _banner(self, is_new: bool) -> None:
        if not self.public_url:
            return
        title = "NEW TUNNEL LINK" if is_new else "WEB TERMINAL READY"
        lines = [
            "",
            paint("36", "  " + "=" * 66),
            paint("1", "  " + title),
            paint("36", "  " + "=" * 66),
            "  Link : " + paint("1;36", self.public_url),
            "  If it does not open yet, wait a few seconds for DNS.",
            "  Keep this process running. Ctrl+C stops it.",
            "  Anyone with this link can type into the shell.",
            "",
        ]
        try:
            print("\n".join(lines), flush=True)
        except (BrokenPipeError, OSError):
            pass

    def summary(self) -> str:
        if self.public_url:
            return f"tunnel {self.status} | {self.public_url}"
        if self.mode == "cloudflare":
            return f"tunnel {self.status}"
        return "local only"


def safe_getcwd() -> str:
    try:
        return os.getcwd()
    except OSError:
        return str(Path.home())


def print_startup(cfg: Config, state: SessionState, local_url: str) -> None:
    mode = "Google Colab" if is_colab() else ("Google Cloud Shell" if is_cloud_shell() else platform.node())
    lines = [
        "",
        paint("1", f"  {APP} v{VERSION}"),
        paint("2", "  single-file terminal over Cloudflare Tunnel"),
        "",
        f"  host   : {mode} | {platform.machine()} | python {platform.python_version()}",
        f"  shell  : {cfg.shell}",
        f"  cwd    : {cfg.cwd}",
        f"  local  : {paint('36', local_url)}",
    ]
    if cfg.no_tunnel:
        lines.append("  public : local only (SSHX_CF_NO_TUNNEL=1)")
    elif cfg.tunnel_token:
        lines.append("  public : named tunnel starting ...")
    else:
        lines.append("  public : quick tunnel starting ...")
    lines.append(f"  session: {SESSION_FILE}")
    lines.append("")
    if cfg.no_tunnel:
        lines.append("  Local-only mode. Open the local link above.")
    else:
        lines.append("  Preparing the tunnel. The share link will print below in a moment.")
    lines.extend(["  Keep this process alive. Ctrl+C to stop.", ""])
    try:
        print("\n".join(lines), flush=True)
    except (BrokenPipeError, OSError):
        pass


# --------------------------------------------------------------------------- #
# Cloudflare tunnel supervisor
# --------------------------------------------------------------------------- #

class Tunnel:
    def __init__(
        self,
        cf_bin: str,
        port: int,
        token: str,
        state: SessionState,
        protocol: str,
        tunnel_token: str | None,
        hostname: str | None,
    ) -> None:
        self.cf_bin = cf_bin
        self.port = port
        self.token = token
        self.state = state
        self.protocol = protocol
        self.tunnel_token = tunnel_token
        self.hostname = hostname
        self.proc: asyncio.subprocess.Process | None = None
        self.stop_event = asyncio.Event()
        self.url: str | None = None
        self.registered = False
        self.rate_limited = False
        self.last_lines: deque[str] = deque(maxlen=24)
        self.last_error_log = 0.0
        self.restarts = 0

    def command(self) -> tuple[list[str], dict[str, str]]:
        env = os.environ.copy()
        command = [
            self.cf_bin,
            "tunnel",
            "--no-autoupdate",
            "--protocol",
            self.protocol,
            "--loglevel",
            "info",
        ]
        if self.tunnel_token:
            command.append("run")
            env["TUNNEL_TOKEN"] = self.tunnel_token
        else:
            command.extend(["--url", f"http://127.0.0.1:{self.port}"])
        return command, env

    async def run(self) -> None:
        if self.stop_event.is_set():
            return
        backoff = 1.0
        while not self.stop_event.is_set():
            self.url = None
            self.registered = False
            self.rate_limited = False
            command, env = self.command()
            started = time.monotonic()
            self.state.status = "starting"
            self.state.write()
            try:
                proc = await asyncio.create_subprocess_exec(
                    *command,
                    stdin=asyncio.subprocess.DEVNULL,
                    stdout=asyncio.subprocess.PIPE,
                    stderr=asyncio.subprocess.STDOUT,
                    env=env,
                    limit=1024 * 1024,
                    start_new_session=True,
                )
            except Exception as exc:  # noqa: BLE001
                log(f"tunnel start failed: {exc}", "error")
                await self._sleep(5.0)
                continue

            self.proc = proc
            log(f"tunnel: cloudflared started (pid {proc.pid}, protocol {self.protocol})")
            reader = asyncio.create_task(self._read_logs(proc))
            published = False
            no_url_deadline = started + 45.0

            try:
                while not self.stop_event.is_set() and proc.returncode is None:
                    now = time.monotonic()
                    if not published:
                        if self.tunnel_token and self.hostname:
                            # A named tunnel has a fixed hostname. Publish it
                            # once the edge connection is registered so users
                            # do not open a dead link during startup.
                            if self.registered or now - started >= 18.0:
                                self._publish("")
                                published = True
                        elif self.url:
                            if self.registered or now - started >= 18.0:
                                self._publish(self.url)
                                published = True
                        elif now >= no_url_deadline:
                            log("tunnel: no URL after 45s; restarting cloudflared", "warn")
                            await self._terminate(proc)
                            break
                    await asyncio.sleep(0.4)
                if proc.returncode is None and self.stop_event.is_set():
                    await self._terminate(proc)
                else:
                    try:
                        await asyncio.wait_for(proc.wait(), timeout=5.0)
                    except asyncio.TimeoutError:
                        await self._terminate(proc)
            finally:
                reader.cancel()
                try:
                    await reader
                except (asyncio.CancelledError, Exception):
                    pass
                self.proc = None

            if self.stop_event.is_set():
                break

            lived = time.monotonic() - started
            if lived > 180:
                self.restarts = 0
            self.restarts += 1
            self.state.tunnel_restarts += 1
            if self.tunnel_token and self.hostname:
                self.state.status = "retrying"
            elif published:
                self.state.clear_public("cloudflared exited")
            else:
                self.state.status = "retrying"
            self.state.write()

            if self.rate_limited:
                backoff = max(60.0, backoff)
                note = "Cloudflare is rate-limiting quick tunnels; backing off"
            else:
                note = "tunnel process exited"
            tail = ""
            if self.last_lines:
                tail = " | ".join(list(self.last_lines)[-3:])
            log(
                f"{note}; restarting in {int(backoff)}s "
                f"(attempt {self.restarts})" + (f" | {tail[:400]}" if tail else ""),
                "warn",
            )
            await self._sleep(backoff)
            backoff = min(60.0, backoff * 2.0 if lived < 60 else 3.0)

    def _publish(self, base_url: str) -> None:
        base_url = base_url.rstrip("/")
        if self.tunnel_token and self.hostname:
            url = f"https://{self.hostname}/t/{self.token}/"
            display = f"https://{self.hostname}"
        else:
            url = f"{base_url}/t/{self.token}/"
            display = base_url
        self.state.set_public(url)
        log(f"tunnel: live at {display}", "ok")

    async def _read_logs(self, proc: asyncio.subprocess.Process) -> None:
        if not proc.stdout:
            return
        try:
            while True:
                raw = await proc.stdout.readline()
                if not raw:
                    return
                line = ANSI_RE.sub("", raw.decode("utf-8", "replace")).strip()
                if not line:
                    continue
                self.last_lines.append(line[:500])
                match = QUICK_URL_RE.search(line)
                if match:
                    self.url = match.group(0)
                    continue
                low = line.lower()
                if "failed to sufficiently increase receive buffer size" in low:
                    continue
                if "registered tunnel connection" in low:
                    if not self.registered:
                        log("tunnel: edge connection registered", "ok")
                    self.registered = True
                    continue
                if "your quick tunnel has been created" in low:
                    log("tunnel: hostname assigned")
                    continue
                if "rate limit" in low or "429" in low:
                    self.rate_limited = True
                if re.search(r"\b(err|error|failed|fatal|panic)\b", low):
                    now = time.monotonic()
                    if now - self.last_error_log > 12:
                        self.last_error_log = now
                        log(f"cloudflared: {line[:300]}", "warn")
        except asyncio.CancelledError:
            raise
        except Exception:
            return

    async def _terminate(self, proc: asyncio.subprocess.Process) -> None:
        if proc.returncode is not None:
            return
        try:
            proc.terminate()
        except ProcessLookupError:
            return
        except Exception:
            pass
        try:
            await asyncio.wait_for(proc.wait(), timeout=5.0)
        except asyncio.TimeoutError:
            try:
                proc.kill()
            except Exception:
                pass
            try:
                await asyncio.wait_for(proc.wait(), timeout=3.0)
            except Exception:
                pass

    async def _sleep(self, seconds: float) -> None:
        try:
            await asyncio.wait_for(self.stop_event.wait(), timeout=seconds)
        except asyncio.TimeoutError:
            pass

    async def stop(self) -> None:
        self.stop_event.set()
        proc = self.proc
        if proc:
            await self._terminate(proc)


# --------------------------------------------------------------------------- #
# keepalive / Colab helper
# --------------------------------------------------------------------------- #

def is_colab() -> bool:
    if os.environ.get("COLAB_GPU") or os.environ.get("COLAB_TPU_ADDR"):
        return True
    try:
        import google.colab  # type: ignore  # noqa: F401

        return True
    except Exception:
        return False


def is_cloud_shell() -> bool:
    return bool(os.environ.get("CLOUD_SHELL")) or "cloudshell" in platform.node().lower()


def in_ipython() -> bool:
    try:
        from IPython import get_ipython  # type: ignore

        return get_ipython() is not None
    except Exception:
        return False


COLAB_JS = r"""
(function () {
  try {
    if (window.__sshxcfKeepAlive) { return "already"; }
    window.__sshxcfKeepAlive = true;
    function tick() {
      try {
        var target = window;
        try { target = window.top || window; } catch (e) { target = window; }
        var doc = target.document;
        try {
          doc.dispatchEvent(new target.MouseEvent("mousemove", {
            bubbles: true,
            clientX: 20 + Math.random() * 200,
            clientY: 20 + Math.random() * 200
          }));
          doc.dispatchEvent(new target.Event("focus"));
        } catch (e) {}
        var host = doc.querySelector("colab-connect-button");
        var root = host && (host.shadowRoot || host);
        var button = root && (root.querySelector("#connect") || root.querySelector("button"));
        if (button) {
          var label = ((button.innerText || "") + " " +
                       (button.getAttribute("aria-label") || "") + " " +
                       (button.title || "")).toLowerCase();
          if (label.indexOf("connect") !== -1 && label.indexOf("connected") === -1) {
            button.click();
          }
        }
      } catch (e) {}
    }
    setInterval(tick, 30000);
    tick();
    return "ok";
  } catch (e) {
    return "error";
  }
})()
""".strip()

COLAB_MANUAL_JS = r"""// Paste this once into the browser DevTools console on the Colab tab.
// It does two things every 30 seconds:
//   1. generates tiny user-activity events so the idle timer stays quiet
//   2. clicks Reconnect if the runtime connection has dropped
setInterval(function () {
  try {
    var host = document.querySelector("colab-connect-button");
    var root = host && (host.shadowRoot || host);
    var button = root && (root.querySelector("#connect") || root.querySelector("button"));
    var label = button ? (((button.innerText || "") + " " +
                 (button.getAttribute("aria-label") || "")).toLowerCase()) : "";
    if (button && label.indexOf("connect") !== -1 && label.indexOf("connected") === -1) {
      button.click();
    }
    document.dispatchEvent(new MouseEvent("mousemove", { bubbles: true }));
    document.dispatchEvent(new Event("focus"));
  } catch (e) {}
}, 30000);
"""


def install_colab_helper(disabled: bool) -> None:
    if disabled or not is_colab():
        return
    try:
        ensure_cache()
        atomic_write_text(COLAB_JS_FILE, COLAB_MANUAL_JS, mode=0o600)
    except OSError:
        pass

    if not in_ipython():
        log(
            "Colab detected. For the browser keepalive, run this script with "
            "%run instead of !python, or keep the notebook tab open.",
            "warn",
        )
        return

    box: dict[str, object] = {}

    def worker() -> None:
        try:
            from google.colab import output as colab_output  # type: ignore

            box["value"] = colab_output.eval_js(COLAB_JS)
        except Exception as exc:  # noqa: BLE001
            box["error"] = repr(exc)

    thread = threading.Thread(target=worker, daemon=True, name="colab-keepalive")
    thread.start()
    thread.join(6.0)
    if thread.is_alive():
        log(
            "Colab keepalive call timed out; paste "
            f"{COLAB_JS_FILE} into DevTools if you want the reconnect helper.",
            "warn",
        )
    elif "error" in box:
        log(
            "Colab browser keepalive unavailable; paste "
            f"{COLAB_JS_FILE} into DevTools if you want it.",
            "warn",
        )
    else:
        log("Colab: browser keepalive helper installed (best effort)")

    log(
        "Colab hard runtime limits still apply; this only reduces idle "
        "disconnects.",
    )


async def keepalive_loop(
    state: SessionState,
    hub: Hub,
    stop: asyncio.Event,
    interval: float,
    enabled: bool,
) -> None:
    if not enabled:
        return
    last_visible = time.monotonic()
    try:
        while not stop.is_set():
            try:
                await asyncio.wait_for(stop.wait(), timeout=interval)
                break
            except asyncio.TimeoutError:
                pass
            if sys.stdout.isatty():
                try:
                    # OSC 0 is invisible in a normal terminal. It is output
                    # activity for consoles that close idle sessions.
                    sys.stdout.write("\x1b]0;sshx-cf\x07")
                    sys.stdout.flush()
                except (BrokenPipeError, OSError):
                    pass
            now = time.monotonic()
            if now - last_visible >= VISIBLE_HEARTBEAT_INTERVAL:
                last_visible = now
                log(
                    f"alive {fmt_duration(time.time() - state.started)} | "
                    f"{hub.viewer_count} viewer(s) | {state.summary()}"
                )
    except asyncio.CancelledError:
        raise
    except Exception as exc:  # noqa: BLE001
        log(f"keepalive error: {exc}", "warn")


# --------------------------------------------------------------------------- #
# configuration / entry point
# --------------------------------------------------------------------------- #

def env_flag(name: str) -> bool:
    return os.environ.get(name, "").strip().lower() in ("1", "true", "yes", "on")


@dataclass
class Config:
    """All optional settings come from environment variables.

    The normal command is simply:

        python3 sshx_cf.py

    Nothing has to be configured. The variables below exist only for people
    who want a fixed port, a named tunnel, or a different shell.
    """

    host: str = "127.0.0.1"
    port: int = 0
    token: str | None = None
    shell: str = "/bin/bash"
    cwd: str = ""
    no_tunnel: bool = False
    protocol: str = "http2"
    tunnel_token: str | None = None
    hostname: str | None = None
    cloudflared: str | None = None
    keepalive: float = KEEPALIVE_OSC_INTERVAL
    no_keepalive: bool = False
    no_colab: bool = False
    quiet: bool = False

    @classmethod
    def from_env(cls) -> "Config":
        cfg = cls()
        cfg.host = (os.environ.get("SSHX_CF_HOST") or "127.0.0.1").strip()
        try:
            port = int(os.environ.get("SSHX_CF_PORT", "0"))
            if 0 <= port <= 65535:
                cfg.port = port
        except ValueError:
            pass

        candidate = (os.environ.get("SSHX_CF_TOKEN") or "").strip() or None
        if candidate and TOKEN_RE.match(candidate):
            cfg.token = candidate
        elif candidate:
            log("SSHX_CF_TOKEN is invalid; using a random token", "warn")

        requested_shell = (
            os.environ.get("SSHX_CF_SHELL")
            or os.environ.get("SHELL")
            or "/bin/bash"
        ).strip()
        resolved = shutil.which(requested_shell)
        if not resolved and os.path.isfile(requested_shell):
            resolved = requested_shell
        if not resolved:
            for fallback in ("/bin/bash", "/bin/sh"):
                if os.path.isfile(fallback):
                    resolved = fallback
                    break
        if resolved:
            cfg.shell = resolved

        requested_cwd = (os.environ.get("SSHX_CF_CWD") or safe_getcwd()).strip()
        cfg.cwd = requested_cwd if os.path.isdir(requested_cwd) else safe_getcwd()

        cfg.no_tunnel = env_flag("SSHX_CF_NO_TUNNEL")
        protocol = (os.environ.get("SSHX_CF_PROTOCOL") or "http2").strip().lower()
        cfg.protocol = protocol if protocol in ("auto", "http2", "quic") else "http2"

        cfg.tunnel_token = (
            os.environ.get("CLOUDFLARE_TUNNEL_TOKEN")
            or os.environ.get("TUNNEL_TOKEN")
            or ""
        ).strip() or None
        hostname = (
            os.environ.get("SSHX_CF_HOSTNAME")
            or os.environ.get("TERMSHARE_HOSTNAME")
            or ""
        ).strip()
        if hostname:
            hostname = re.sub(r"^https?://", "", hostname, flags=re.IGNORECASE)
            hostname = hostname.strip("/").lower()
            if HOSTNAME_RE.match(hostname):
                cfg.hostname = hostname
            else:
                log("SSHX_CF_HOSTNAME is invalid; ignoring it", "warn")
        if cfg.hostname and not cfg.tunnel_token:
            log("SSHX_CF_HOSTNAME is only used with a named tunnel token", "warn")
            cfg.hostname = None
        if cfg.tunnel_token and not cfg.hostname:
            log(
                "CLOUDFLARE_TUNNEL_TOKEN needs SSHX_CF_HOSTNAME; using a quick tunnel",
                "warn",
            )
            cfg.tunnel_token = None

        cfg.cloudflared = (
            os.environ.get("SSHX_CF_CLOUDFLARED")
            or os.environ.get("CLOUDFLARED")
            or ""
        ).strip() or None
        try:
            cfg.keepalive = max(
                10.0,
                float(os.environ.get("SSHX_CF_KEEPALIVE", KEEPALIVE_OSC_INTERVAL)),
            )
        except ValueError:
            cfg.keepalive = KEEPALIVE_OSC_INTERVAL
        cfg.no_keepalive = env_flag("SSHX_CF_NO_KEEPALIVE")
        cfg.no_colab = env_flag("SSHX_CF_NO_COLAB")
        cfg.quiet = env_flag("SSHX_CF_QUIET")

        if cfg.no_tunnel:
            cfg.tunnel_token = None
            cfg.hostname = None
        return cfg


def build_env() -> dict[str, str]:
    env = os.environ.copy()
    env["TERM"] = "xterm-256color"
    env["COLORTERM"] = "truecolor"
    env.setdefault("LANG", "C.UTF-8")
    env["TERM_PROGRAM"] = APP
    env["TERM_PROGRAM_VERSION"] = VERSION
    env.setdefault("PYTHONUNBUFFERED", "1")
    return env


async def amain(cfg: Config) -> int:
    ensure_cache()
    token = cfg.token or secrets.token_urlsafe(24)
    if not TOKEN_RE.match(token):
        log("generated token is invalid; this should never happen", "error")
        return 1
    state = SessionState(token, "local" if cfg.no_tunnel else "cloudflare")

    # These are synchronous and happen before the PTY exists. That avoids
    # forking a process while a downloader thread is running.
    assets = Assets()
    cloudflared: str | None = None
    if not cfg.no_tunnel:
        try:
            cloudflared = ensure_cloudflared(cfg.cloudflared)
            log(f"tunnel: using {cloudflared}")
        except Exception as exc:  # noqa: BLE001
            log(f"tunnel unavailable: {exc}", "error")
            log("continuing in local-only mode; install cloudflared and rerun", "warn")
            cfg.no_tunnel = True
            state.mode = "local"

    install_colab_helper(cfg.no_colab)

    terminal = Terminal(
        shell=cfg.shell,
        cwd=cfg.cwd,
        env=build_env(),
        on_data=lambda data: None,
        on_exit=lambda description: None,
    )
    hub = Hub(terminal)
    terminal.on_data = hub.on_data
    terminal.on_exit = hub.on_exit

    loop = asyncio.get_running_loop()
    stop = asyncio.Event()

    def request_stop() -> None:
        stop.set()

    try:
        loop.add_signal_handler(signal.SIGINT, request_stop)
        loop.add_signal_handler(signal.SIGTERM, request_stop)
        try:
            loop.add_signal_handler(signal.SIGHUP, lambda: None)
        except (NotImplementedError, RuntimeError):
            signal.signal(signal.SIGHUP, signal.SIG_IGN)
    except (NotImplementedError, RuntimeError, ValueError):
        # IPython/Colab can run the loop off the main thread.
        try:
            signal.signal(signal.SIGINT, lambda *_: request_stop())
            signal.signal(signal.SIGTERM, lambda *_: request_stop())
            signal.signal(signal.SIGHUP, signal.SIG_IGN)
        except (OSError, ValueError):
            pass

    try:
        terminal.start(loop)
    except Exception as exc:  # noqa: BLE001
        log(f"cannot start shell: {exc}", "error")
        return 1

    server = WebServer(hub, token, assets, cfg.host)
    server.port = cfg.port
    try:
        await server.start()
    except Exception as exc:  # noqa: BLE001
        log(f"cannot bind {cfg.host}:{cfg.port}: {exc}", "error")
        terminal.stop()
        return 1

    display_host = cfg.host
    if display_host in ("0.0.0.0", "::", ""):
        display_host = "127.0.0.1"
    if ":" in display_host and not display_host.startswith("["):
        display_host = f"[{display_host}]"
    state.local_url = f"http://{display_host}:{server.port}/t/{token}/"
    state.write()
    if not cfg.quiet:
        print_startup(cfg, state, state.local_url)

    tunnel: Tunnel | None = None
    tunnel_task: asyncio.Task | None = None
    heartbeat_task = asyncio.create_task(hub.heartbeat_loop(stop))
    keepalive_task = asyncio.create_task(
        keepalive_loop(
            state,
            hub,
            stop,
            cfg.keepalive,
            not cfg.no_keepalive,
        )
    )

    if not cfg.no_tunnel and cloudflared:
        tunnel = Tunnel(
            cf_bin=cloudflared,
            port=server.port,
            token=token,
            state=state,
            protocol=cfg.protocol,
            tunnel_token=cfg.tunnel_token,
            hostname=cfg.hostname,
        )
        tunnel_task = asyncio.create_task(tunnel.run())
    elif cfg.no_tunnel:
        state.status = "local"
        state.write()
        if not cfg.quiet:
            log(f"local only: {state.local_url}", "ok")
            if cfg.host not in ("127.0.0.1", "localhost", "::1"):
                log(
                    "warning: the local server is bound to a non-loopback address "
                    "and is not protected by HTTPS",
                    "warn",
                )

    try:
        await stop.wait()
    finally:
        stop.set()
        if tunnel:
            await tunnel.stop()
        for task in (tunnel_task, heartbeat_task, keepalive_task):
            if task and not task.done():
                task.cancel()
        for task in (tunnel_task, heartbeat_task, keepalive_task):
            if task:
                try:
                    await task
                except (asyncio.CancelledError, Exception):
                    pass
        await hub.close_all()
        terminal.stop()
        await server.close()
        state.stopped = True
        state.status = "stopped"
        state.write()
        log("stopped. The shell and tunnel are closed.")

    return 0


def main() -> int:
    try:
        signal.signal(signal.SIGHUP, signal.SIG_IGN)
    except (OSError, ValueError):
        pass
    cfg = Config.from_env()
    try:
        return asyncio.run(amain(cfg))
    except KeyboardInterrupt:
        return 130
    except Exception as exc:  # noqa: BLE001
        log(f"fatal: {exc}", "error")
        return 1


# The UI is injected here by the build step. Keeping it as a raw triple-quoted
# string means the final file is still just one Python file with no assets on
# disk (xterm itself is cached on first run).
HTML = r"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1, maximum-scale=1, user-scalable=no, viewport-fit=cover">
<meta name="color-scheme" content="dark">
<meta name="theme-color" content="#0b0b0f">
<title>sshx-cf</title>
<link rel="icon" href="data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 32 32'%3E%3Crect width='32' height='32' rx='8' fill='%230b0b0f'/%3E%3Cpath d='M8 11l5 5-5 5M16 21h8' stroke='%23a78bfa' stroke-width='2.4' fill='none' stroke-linecap='round' stroke-linejoin='round'/%3E%3C/svg%3E">
<link rel="stylesheet" href="assets/xterm.css">
<style>
:root {
  --bg: #0a0a0d;
  --panel: #111116;
  --panel-2: #16161d;
  --border: #24242d;
  --text: #e8e8ef;
  --muted: #8b8b9a;
  --dim: #5c5c69;
  --accent: #a78bfa;
  --green: #4ade80;
  --amber: #fbbf24;
  --red: #f87171;
  --mono: ui-monospace, SFMono-Regular, "SF Mono", Menlo, Monaco, Consolas, "Liberation Mono", "Courier New", monospace;
}
* { box-sizing: border-box; }
html, body { height: 100%; margin: 0; background: var(--bg); color: var(--text); overflow: hidden; }
body { font-family: var(--mono); overscroll-behavior: none; -webkit-tap-highlight-color: transparent; }
button { font-family: inherit; }
#app { height: 100%; display: flex; flex-direction: column; }
@supports (height: 100dvh) { #app { height: 100dvh; } }

#bar {
  flex: 0 0 auto; height: 50px; display: flex; align-items: center; gap: 12px;
  padding: 0 14px; border-bottom: 1px solid var(--border);
  background: rgba(17, 17, 22, .88); backdrop-filter: blur(14px);
  position: relative; z-index: 20; padding-top: env(safe-area-inset-top);
  height: calc(50px + env(safe-area-inset-top));
}
.brand { display: flex; align-items: center; gap: 8px; font-size: 14px; font-weight: 700; letter-spacing: -.02em; white-space: nowrap; }
.brand .mark {
  width: 20px; height: 20px; border: 1.5px solid var(--accent); border-radius: 6px;
  display: grid; place-items: center; color: var(--accent); font-size: 10px; font-weight: 700;
  box-shadow: 0 0 18px rgba(167, 139, 250, .16); flex: 0 0 auto;
}
.brand .tag { color: var(--accent); font-weight: 600; }
.status { display: flex; align-items: center; gap: 7px; color: var(--muted); font-size: 11px; white-space: nowrap; }
.dot { width: 7px; height: 7px; border-radius: 50%; background: var(--amber); box-shadow: 0 0 0 3px rgba(251, 191, 36, .10); transition: background .2s, box-shadow .2s; }
body[data-state="online"] .dot { background: var(--green); box-shadow: 0 0 0 3px rgba(74, 222, 128, .10); }
body[data-state="reconnecting"] .dot { background: var(--amber); animation: pulse 1.15s ease-in-out infinite; }
body[data-state="offline"] .dot { background: var(--red); box-shadow: 0 0 0 3px rgba(248, 113, 113, .10); }
@keyframes pulse { 0%, 100% { opacity: 1; } 50% { opacity: .35; } }
.spacer { flex: 1 1 auto; }
.meta { color: var(--dim); font-size: 11px; font-variant-numeric: tabular-nums; white-space: nowrap; }
.meta b { color: var(--muted); font-weight: 500; }
.actions { display: flex; align-items: center; gap: 2px; }
.btn {
  appearance: none; border: 1px solid transparent; background: transparent; color: var(--muted);
  font-size: 11px; line-height: 1; padding: 8px 9px; border-radius: 7px; cursor: pointer;
  transition: background .15s, color .15s, border-color .15s; white-space: nowrap;
}
.btn:hover { background: var(--panel-2); color: var(--text); }
.btn:active { transform: translateY(1px); }
.btn:focus-visible { outline: 2px solid var(--accent); outline-offset: 2px; }
.btn.primary { border-color: var(--border); background: var(--panel-2); color: var(--text); }
.btn.primary:hover { border-color: #373744; }

#main {
  position: relative; flex: 1 1 auto; min-height: 0; padding: 10px 12px 12px;
  background:
    radial-gradient(1100px 600px at 50% -20%, rgba(167, 139, 250, .055), transparent 60%),
    var(--bg);
}
#terminal { width: 100%; height: 100%; }
.xterm { height: 100%; }
.xterm-viewport::-webkit-scrollbar { width: 10px; }
.xterm-viewport::-webkit-scrollbar-track { background: transparent; }
.xterm-viewport::-webkit-scrollbar-thumb { background: #2b2b36; border-radius: 10px; border: 2px solid var(--bg); }
.xterm-viewport::-webkit-scrollbar-thumb:hover { background: #3a3a48; }

#overlay {
  position: absolute; inset: 0; z-index: 10; display: flex; align-items: center; justify-content: center;
  flex-direction: column; gap: 14px; background: rgba(10, 10, 13, .86);
  backdrop-filter: blur(4px); transition: opacity .18s ease; padding: 24px; text-align: center;
}
#overlay.hidden { opacity: 0; pointer-events: none; }
.spinner { width: 22px; height: 22px; border: 2px solid #292933; border-top-color: var(--accent); border-radius: 50%; animation: spin .8s linear infinite; }
@keyframes spin { to { transform: rotate(360deg); } }
.overlay-title { font-size: 13px; color: var(--text); }
.overlay-sub { font-size: 11px; color: var(--dim); max-width: 440px; line-height: 1.7; }
.overlay-sub b { color: var(--muted); font-weight: 500; }

#notice {
  position: absolute; z-index: 9; top: 14px; left: 50%; transform: translateX(-50%) translateY(-6px);
  padding: 8px 12px; border: 1px solid #3a3220; background: rgba(50, 41, 18, .92);
  color: #f4d58a; border-radius: 8px; font-size: 11px; opacity: 0; pointer-events: none;
  transition: opacity .18s, transform .18s; white-space: nowrap; backdrop-filter: blur(8px);
}
#notice.show { opacity: 1; transform: translateX(-50%) translateY(0); }
#notice.error { border-color: #4a2424; background: rgba(54, 21, 21, .94); color: #fca5a5; }

#touchbar {
  display: none; flex: 0 0 auto; gap: 3px; padding: 6px 8px calc(6px + env(safe-area-inset-bottom));
  border-top: 1px solid var(--border); background: rgba(17, 17, 22, .96);
  overflow-x: auto; scrollbar-width: none;
}
#touchbar::-webkit-scrollbar { display: none; }
#touchbar button {
  appearance: none; border: 1px solid var(--border); background: var(--panel-2); color: var(--muted);
  border-radius: 6px; padding: 7px 10px; font-size: 11px; min-width: 34px; cursor: pointer;
  flex: 0 0 auto;
}
#touchbar button:active { background: #242430; color: var(--text); }

#toast {
  position: fixed; z-index: 50; left: 50%; bottom: calc(22px + env(safe-area-inset-bottom));
  transform: translateX(-50%) translateY(10px); background: #1b1b24; color: var(--text);
  border: 1px solid #333341; border-radius: 8px; padding: 9px 13px; font-size: 11px;
  opacity: 0; pointer-events: none; transition: opacity .16s, transform .16s;
  box-shadow: 0 10px 30px rgba(0, 0, 0, .4); max-width: calc(100vw - 32px);
}
#toast.show { opacity: 1; transform: translateX(-50%) translateY(0); }

@media (max-width: 760px) {
  #bar { gap: 8px; padding-left: 10px; padding-right: 8px; }
  .status span:last-child { display: none; }
  .meta.latency { display: none; }
  .btn { padding: 8px 7px; }
  #main { padding: 7px 8px 8px; }
}
@media (pointer: coarse) {
  #touchbar { display: flex; }
}
@media (prefers-reduced-motion: reduce) {
  *, *::before, *::after { animation-duration: .001ms !important; animation-iteration-count: 1 !important; transition-duration: .001ms !important; }
}
</style>
</head>
<body data-state="connecting">
<div id="app">
  <header id="bar">
    <div class="brand"><span class="mark">&gt;_</span><span>sshx<span class="tag">·cf</span></span></div>
    <div class="status"><span class="dot"></span><span id="statusText">connecting</span></div>
    <div class="spacer"></div>
    <div class="meta" id="viewers"><b>1</b> viewer</div>
    <div class="meta latency" id="latency"><b>—</b> ms</div>
    <div class="actions">
      <button class="btn primary" id="shareBtn" type="button" title="Copy the share link">Copy link</button>
      <button class="btn" id="reconnectBtn" type="button" title="Reconnect now">Reconnect</button>
      <button class="btn" id="fullBtn" type="button" title="Toggle fullscreen">Fullscreen</button>
    </div>
  </header>
  <main id="main">
    <div id="terminal" aria-label="Terminal"></div>
    <div id="overlay">
      <div class="spinner"></div>
      <div class="overlay-title" id="overlayTitle">connecting to terminal…</div>
      <div class="overlay-sub" id="overlaySub">The session starts instantly. If the tunnel was just created, it can take a few seconds.</div>
    </div>
    <div id="notice"></div>
  </main>
  <div id="touchbar" aria-label="Terminal shortcuts">
    <button type="button" data-seq="&#27;">Esc</button>
    <button type="button" data-seq="&#9;">Tab</button>
    <button type="button" data-seq="&#3;">^C</button>
    <button type="button" data-seq="&#4;">^D</button>
    <button type="button" data-seq="&#26;">^Z</button>
    <button type="button" data-seq="&#13;">Enter</button>
    <button type="button" data-seq="&#27;[A">↑</button>
    <button type="button" data-seq="&#27;[B">↓</button>
    <button type="button" data-seq="&#27;[D">←</button>
    <button type="button" data-seq="&#27;[C">→</button>
  </div>
  <div id="toast" role="status" aria-live="polite"></div>
</div>
<script src="assets/xterm.js"></script>
<script src="assets/addon-fit.js"></script>
<script>
(function () {
  "use strict";

  var termEl = document.getElementById("terminal");
  var overlay = document.getElementById("overlay");
  var overlayTitle = document.getElementById("overlayTitle");
  var overlaySub = document.getElementById("overlaySub");
  var statusText = document.getElementById("statusText");
  var viewersEl = document.getElementById("viewers");
  var latencyEl = document.getElementById("latency");
  var notice = document.getElementById("notice");
  var toastEl = document.getElementById("toast");

  function setState(name, text) {
    document.body.dataset.state = name;
    statusText.textContent = text;
  }

  function hideOverlay() {
    overlay.classList.add("hidden");
  }

  function showOverlay(title, sub) {
    overlay.classList.remove("hidden");
    overlayTitle.textContent = title;
    if (sub) overlaySub.textContent = sub;
  }

  var noticeTimer = 0;
  function showNotice(text, isError) {
    notice.textContent = text;
    notice.classList.toggle("error", !!isError);
    notice.classList.add("show");
    clearTimeout(noticeTimer);
    if (isError) {
      noticeTimer = setTimeout(function () { notice.classList.remove("show"); }, 7000);
    }
  }
  function hideNotice() {
    clearTimeout(noticeTimer);
    notice.classList.remove("show");
  }

  var toastTimer = 0;
  function toast(text) {
    toastEl.textContent = text;
    toastEl.classList.add("show");
    clearTimeout(toastTimer);
    toastTimer = setTimeout(function () { toastEl.classList.remove("show"); }, 2200);
  }

  if (!window.Terminal) {
    showOverlay("terminal assets failed to load", "Refresh the page. If this keeps happening, the Cloudflare tunnel is not serving the terminal assets.");
    setState("offline", "offline");
    return;
  }
  if (!window.FitAddon || !window.FitAddon.FitAddon) {
    showOverlay("terminal addon failed to load", "Refresh the page to try again.");
    setState("offline", "offline");
    return;
  }

  var term = new Terminal({
    cursorBlink: true,
    cursorStyle: "bar",
    cursorWidth: 2,
    fontFamily: 'ui-monospace, SFMono-Regular, "SF Mono", Menlo, Monaco, Consolas, "Liberation Mono", "Courier New", monospace',
    fontSize: 14,
    fontWeight: "400",
    fontWeightBold: "600",
    lineHeight: 1.18,
    letterSpacing: 0,
    scrollback: 12000,
    scrollOnUserInput: true,
    smoothScrollDuration: 0,
    fastScrollSensitivity: 5,
    rightClickSelectsWord: true,
    macOptionIsMeta: true,
    allowTransparency: true,
    theme: {
      background: "#0a0a0d",
      foreground: "#d8d8e2",
      cursor: "#a78bfa",
      cursorAccent: "#0a0a0d",
      selectionBackground: "#3b2d63",
      selectionForeground: "#ffffff",
      black: "#1c1c24",
      red: "#f07178",
      green: "#7ee787",
      yellow: "#e3b341",
      blue: "#79b8ff",
      magenta: "#d2a8ff",
      cyan: "#76e3ea",
      white: "#d8d8e2",
      brightBlack: "#5c5c69",
      brightRed: "#ff8b92",
      brightGreen: "#9be9a8",
      brightYellow: "#f2cc60",
      brightBlue: "#a5d6ff",
      brightMagenta: "#e2c5ff",
      brightCyan: "#a2f7ff",
      brightWhite: "#ffffff"
    }
  });

  var fitAddon = new FitAddon.FitAddon();
  term.loadAddon(fitAddon);
  term.open(termEl);

  var ws = null;
  var gen = 0;
  var retry = 0;
  var reconnectTimer = 0;
  var lastRx = performance.now();
  var pendingInput = [];
  var pendingBytes = 0;
  var encoder = new TextEncoder();
  var fitTimer = 0;
  var disposed = false;

  function wsURL() {
    var proto = location.protocol === "https:" ? "wss:" : "ws:";
    var path = location.pathname;
    if (path.charAt(path.length - 1) !== "/") path += "/";
    return proto + "//" + location.host + path + "ws";
  }

  function sendControl(obj) {
    if (!ws || ws.readyState !== WebSocket.OPEN) return false;
    try {
      ws.send(JSON.stringify(obj));
      return true;
    } catch (e) {
      return false;
    }
  }

  function sendInput(data) {
    if (!data) return;
    if (ws && ws.readyState === WebSocket.OPEN) {
      try { ws.send(encoder.encode(data)); } catch (e) {}
      return;
    }
    if (pendingBytes < 16384) {
      pendingInput.push(data);
      pendingBytes += data.length;
    }
  }

  function flushInput() {
    if (!ws || ws.readyState !== WebSocket.OPEN) return;
    var data = pendingInput.join("");
    pendingInput = [];
    pendingBytes = 0;
    if (!data) return;
    try { ws.send(encoder.encode(data)); } catch (e) {}
  }

  function sendResize() {
    sendControl({ t: "resize", cols: term.cols, rows: term.rows });
  }

  function fitNow() {
    try {
      fitAddon.fit();
    } catch (e) {
      return;
    }
    sendResize();
  }

  function scheduleFit() {
    clearTimeout(fitTimer);
    fitTimer = setTimeout(fitNow, 60);
  }

  function updateViewers(n) {
    var count = Math.max(0, Number(n) || 0);
    viewersEl.innerHTML = "<b>" + count + "</b> viewer" + (count === 1 ? "" : "s");
  }

  function ping() {
    if (!sendControl({ t: "ping", ts: performance.now() })) return;
  }

  function handleMessage(raw) {
    var msg;
    try { msg = JSON.parse(raw); } catch (e) { return; }
    if (!msg || typeof msg !== "object") return;
    if (msg.t === "hello") {
      // The server always follows hello with a full terminal snapshot.
      try { term.reset(); } catch (e) {}
      hideOverlay();
      hideNotice();
      if (typeof msg.viewers === "number") updateViewers(msg.viewers);
      lastRx = performance.now();
      setTimeout(function () { try { term.scrollToBottom(); } catch (e) {} }, 30);
      return;
    }
    if (msg.t === "viewers") {
      updateViewers(msg.n);
      return;
    }
    if (msg.t === "pong") {
      var rtt = Math.max(0, Math.round(performance.now() - Number(msg.ts || 0)));
      latencyEl.innerHTML = "<b>" + (rtt > 999 ? "999+" : rtt) + "</b> ms";
      return;
    }
    if (msg.t === "hb") {
      return;
    }
    if (msg.t === "error") {
      showNotice(String(msg.message || "server error"), true);
      return;
    }
  }

  function scheduleReconnect() {
    clearTimeout(reconnectTimer);
    var delay = Math.min(5000, 140 * Math.pow(1.55, retry++)) + Math.random() * 120;
    if (retry >= 8) {
      showNotice("Still offline. If the tunnel restarted, open the newest link printed in the console.", true);
    }
    reconnectTimer = setTimeout(connect, delay);
  }

  function connect() {
    if (disposed) return;
    if (ws && (ws.readyState === WebSocket.OPEN || ws.readyState === WebSocket.CONNECTING)) return;
    clearTimeout(reconnectTimer);
    setState("connecting", "connecting");
    showNotice("Connecting to the terminal…", false);

    var socket;
    try {
      socket = new WebSocket(wsURL());
    } catch (e) {
      setState("offline", "offline");
      showNotice("Cannot create the WebSocket connection.", true);
      scheduleReconnect();
      return;
    }

    var myGen = ++gen;
    ws = socket;
    socket.binaryType = "arraybuffer";

    socket.onopen = function () {
      if (myGen !== gen) return;
      retry = 0;
      lastRx = performance.now();
      setState("online", "connected");
      hideNotice();
      sendResize();
      flushInput();
      ping();
    };

    socket.onmessage = function (event) {
      if (myGen !== gen) return;
      lastRx = performance.now();
      if (typeof event.data === "string") {
        handleMessage(event.data);
        return;
      }
      if (event.data instanceof ArrayBuffer) {
        try { term.write(new Uint8Array(event.data)); } catch (e) {}
        hideOverlay();
        return;
      }
      if (event.data instanceof Blob) {
        event.data.arrayBuffer().then(function (buf) {
          if (myGen !== gen) return;
          try { term.write(new Uint8Array(buf)); } catch (e) {}
          hideOverlay();
        }).catch(function () {});
      }
    };

    socket.onerror = function () {
      try { socket.close(); } catch (e) {}
    };

    socket.onclose = function () {
      if (myGen !== gen) return;
      ws = null;
      setState("reconnecting", "reconnecting");
      showNotice("Connection lost — reconnecting automatically…", false);
      scheduleReconnect();
    };
  }

  term.onData(function (data) {
    sendInput(data);
  });

  term.onResize(function (size) {
    sendControl({ t: "resize", cols: size.cols, rows: size.rows });
  });

  term.onTitleChange(function (title) {
    document.title = title ? title + " · sshx-cf" : "sshx-cf";
  });

  term.attachCustomKeyEventHandler(function (event) {
    if (event.type !== "keydown") return true;
    if (event.ctrlKey && event.shiftKey && (event.key === "C" || event.key === "c")) {
      if (term.hasSelection()) {
        try { navigator.clipboard.writeText(term.getSelection()); } catch (e) {}
        term.clearSelection();
      }
      return false;
    }
    if (event.ctrlKey && event.shiftKey && (event.key === "V" || event.key === "v")) {
      if (navigator.clipboard && navigator.clipboard.readText) {
        navigator.clipboard.readText().then(function (text) {
          if (text) term.paste(text);
        }).catch(function () {});
      }
      return false;
    }
    return true;
  });

  document.getElementById("shareBtn").addEventListener("click", function () {
    var link = location.href;
    if (navigator.clipboard && navigator.clipboard.writeText) {
      navigator.clipboard.writeText(link).then(function () {
        toast("Share link copied");
      }).catch(function () {
        window.prompt("Copy this link:", link);
      });
    } else {
      window.prompt("Copy this link:", link);
    }
    term.focus();
  });

  document.getElementById("reconnectBtn").addEventListener("click", function () {
    retry = 0;
    if (ws) {
      try { ws.close(4000, "manual reconnect"); } catch (e) {}
      ws = null;
    }
    gen++;
    setState("connecting", "connecting");
    connect();
    term.focus();
  });

  document.getElementById("fullBtn").addEventListener("click", function () {
    try {
      if (document.fullscreenElement) {
        document.exitFullscreen();
      } else {
        document.documentElement.requestFullscreen();
      }
    } catch (e) {}
    term.focus();
  });

  Array.prototype.forEach.call(document.querySelectorAll("#touchbar button"), function (button) {
    button.addEventListener("click", function () {
      sendInput(button.getAttribute("data-seq") || "");
      term.focus();
    });
  });

  window.addEventListener("resize", scheduleFit);
  window.addEventListener("orientationchange", function () { setTimeout(scheduleFit, 200); });
  if (window.visualViewport) window.visualViewport.addEventListener("resize", scheduleFit);
  if (window.ResizeObserver) {
    new ResizeObserver(scheduleFit).observe(termEl);
  }

  window.addEventListener("online", function () {
    setState("reconnecting", "reconnecting");
    retry = 0;
    clearTimeout(reconnectTimer);
    connect();
  });
  window.addEventListener("offline", function () {
    setState("offline", "offline");
    showNotice("Network is offline. Waiting for it to return…", true);
  });
  document.addEventListener("visibilitychange", function () {
    if (!document.hidden) {
      lastRx = performance.now();
      if (!ws || ws.readyState > 1) {
        retry = 0;
        clearTimeout(reconnectTimer);
        connect();
      }
    }
  });

  setInterval(function () {
    if (!ws || ws.readyState !== WebSocket.OPEN) return;
    ping();
    if (performance.now() - lastRx > 75000) {
      try { ws.close(4001, "heartbeat timeout"); } catch (e) {}
    }
  }, 15000);

  // Keep the screen awake on mobile after the first interaction.
  var wakeLock = null;
  function acquireWakeLock() {
    if (!navigator.wakeLock || document.hidden) return;
    navigator.wakeLock.request("screen").then(function (lock) {
      wakeLock = lock;
      lock.addEventListener("release", function () { wakeLock = null; });
    }).catch(function () {});
  }
  document.addEventListener("pointerdown", function () {
    acquireWakeLock();
  }, { once: true });
  document.addEventListener("visibilitychange", function () {
    if (!document.hidden) acquireWakeLock();
  });

  if (document.fonts && document.fonts.ready) {
    document.fonts.ready.then(scheduleFit).catch(function () {});
  }

  setTimeout(function () {
    try { fitAddon.fit(); } catch (e) {}
    term.focus();
  }, 30);

  connect();
})();
</script>
</body>
</html>
"""


if __name__ == "__main__":
    raise SystemExit(main())
