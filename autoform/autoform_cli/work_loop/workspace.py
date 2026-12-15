"""The directories a sandboxed process may write, and how the loop touches them afterwards.

A worker keeps three kinds of directory. The loop's own (``loop/``) hold what only the loop writes and
reads: the transcripts, the prompts, the empty ``gh`` configuration, the Git configuration the checks read,
the scratch of a publication check. The agent's (``agent/``) and the checks' (``checks/``) are the only ones
bound writable into a sandbox, and the loop recreates each of them before the run that uses it, so nothing
an earlier run left — a directory replaced by a symbolic link into the operator's home, above all — is there
when the loop writes or reads again.

Recreating is not enough on its own, since a process that outlives its run could swap a link in afterwards.
So the loop reads and writes these paths only after the run has ended and everything it started has been
stopped (``lean_probe.end_session``), and every such access opens the final component with ``O_NOFOLLOW``
and refuses a path whose parents are not real directories.
"""

from __future__ import annotations

import os
import shutil
import stat
from pathlib import Path


class UnsafePath(RuntimeError):
    """A path under a directory a sandbox may write is not what the loop left there."""


def fresh_directory(path: Path) -> Path:
    """An empty directory at ``path``, whatever was there: a link is unlinked, a directory removed.

    ``shutil.rmtree`` is used only where it is proof against a link swapped in while it walks
    (``avoids_symlink_attacks``); elsewhere the directory must already be gone.
    """

    if path.is_symlink():
        path.unlink()
    elif path.exists():
        if not shutil.rmtree.avoids_symlink_attacks:  # pragma: no cover - platform-dependent
            raise UnsafePath(f"cannot remove {path} safely on this platform")
        shutil.rmtree(path)
    path.mkdir(parents=True)
    return path


def real_directory(path: Path) -> Path:
    """``path``, once every component of it is a real directory; else :class:`UnsafePath`."""

    for parent in (*reversed(path.parents), path):
        if parent.is_symlink():
            raise UnsafePath(f"{parent} is a symbolic link")
    if not path.is_dir():
        raise UnsafePath(f"{path} is not a directory")
    return path


def make_directories(root: Path, *names: str, mode: int = 0o700) -> Path:
    """``root / names...``, each component made where it is missing and checked with ``lstat``; the last.

    ``Path.mkdir(parents=True)`` follows a link at any component, so a directory a run replaced with a link
    would have the next one made wherever that link points. Here ``mkdir`` meets a link as something that
    exists, and ``lstat`` then refuses it rather than descending through it: :class:`UnsafePath`.
    """

    path = real_directory(root)
    for name in names:
        path = path / name
        try:
            os.mkdir(path, mode)
        except FileExistsError:
            pass
        found = os.lstat(path)
        if stat.S_ISLNK(found.st_mode):
            raise UnsafePath(f"{path} is a symbolic link")
        if not stat.S_ISDIR(found.st_mode):
            raise UnsafePath(f"{path} is not a directory")
    return path


def read_bytes(path: Path, *, limit: int = 1 << 24) -> bytes:
    """The bytes of ``path``, opened without following a link and with its parents checked."""

    real_directory(path.parent)
    handle = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        return os.read(handle, limit)
    finally:
        os.close(handle)


def write_text(path: Path, text: str, *, mode: int = 0o600) -> None:
    """Write ``text`` to ``path``, replacing whatever is there and following no link."""

    real_directory(path.parent)
    path.unlink(missing_ok=True)
    with open(os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, mode), "w",
              encoding="utf-8") as out:
        out.write(text)


def write_bytes(path: Path, data: bytes, *, mode: int = 0o600) -> None:
    """Write ``data`` to ``path``, replacing whatever is there and following no link."""

    real_directory(path.parent)
    path.unlink(missing_ok=True)
    with open(os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, mode), "wb") as out:
        out.write(data)


def remove(path: Path) -> None:
    """Remove a file or a link at ``path``, following neither."""

    try:
        path.unlink()
    except (FileNotFoundError, IsADirectoryError, PermissionError):
        pass
