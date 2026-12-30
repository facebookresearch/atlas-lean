"""Which Lean module Lake builds each source file as, read from the ``[[lean_lib]]`` targets of ``lakefile.toml``.

``autoform submission create --local-checks`` builds the library modules a branch adds or modifies; this module says
which modules those are. Lake builds from ``lakefile.lean`` when a project has one, and only Lake can evaluate that
file, so such a project is refused rather than read from a ``lakefile.toml`` Lake would not use.
"""

from __future__ import annotations

import os
import stat
import tomllib
from dataclasses import dataclass
from pathlib import Path

#: The largest ``lakefile.toml`` read.
_LIMIT = 64 * 1024 * 1024


class LakeConfigError(RuntimeError):
    """The project's Lake configuration cannot be read; the message says why."""


@dataclass(frozen=True, slots=True)
class LeanLibrary:
    """One ``lean_lib`` target: where its modules live and what they are called.

    ``globs`` is ``None`` when the target sets none, so that, as in Lake, each
    root is its own glob; an empty tuple, from ``globs = []``, selects no module.
    """

    name: str
    src_dir: Path
    roots: tuple[str, ...]
    globs: tuple[str, ...] | None = None


def lean_libraries(lean_root: str | Path) -> tuple[LeanLibrary, ...]:
    """Read the project's library targets from its ``lakefile.toml``.

    As in Lake, a library's ``srcDir`` is relative to the package's ``srcDir``,
    which is also the source directory of a package without library targets.
    """

    root = Path(lean_root).expanduser().resolve()
    if (root / "lakefile.lean").exists() or (root / "lakefile.lean").is_symlink():
        raise LakeConfigError(f"{root} has a lakefile.lean, which only Lake can read; autoform reads lakefile.toml")
    text = _read(root / "lakefile.toml")
    if text is None:
        raise LakeConfigError(f"no lakefile.toml in {root}")
    try:
        # Lake reads TOML 1.0, as tomllib does on every Python autoform supports (below 3.15, which parses 1.1).
        config = tomllib.loads(text.decode("utf-8"))
    except (UnicodeError, tomllib.TOMLDecodeError) as exc:
        raise LakeConfigError(f"cannot parse the Lake configuration of {root}: {exc}") from exc
    except (RecursionError, ValueError) as exc:
        raise LakeConfigError(
            f"cannot safely parse the Lake configuration of {root}: it exceeds the parser's limits"
        ) from exc

    package_src = root / str(config.get("srcDir", "."))
    entries = config.get("lean_lib", [])
    if not isinstance(entries, list) or not all(isinstance(entry, dict) for entry in entries):
        raise LakeConfigError(
            f"cannot read the lean_lib targets of {root}: Lake expects an array of tables, written [[lean_lib]]"
        )
    libraries: list[LeanLibrary] = []
    for entry in entries:
        if not isinstance(entry.get("name"), str):
            raise LakeConfigError(f"cannot read the lean_lib targets of {root}: a [[lean_lib]] target has no string name")
        name = entry["name"]
        roots = entry.get("roots")
        if not isinstance(roots, list) or not all(isinstance(item, str) for item in roots):
            roots = [name]
        # Lake accepts one glob or an array.
        globs = entry.get("globs")
        if isinstance(globs, str):
            globs = [globs]
        if not isinstance(globs, list) or not all(isinstance(item, str) for item in globs):
            globs = None
        libraries.append(
            LeanLibrary(
                name=name,
                src_dir=(package_src / str(entry.get("srcDir", "."))).resolve(),
                roots=tuple(roots),
                globs=None if globs is None else tuple(globs),
            )
        )
    if not libraries:
        package = config.get("name")
        if not isinstance(package, str) or not package:
            raise LakeConfigError(f"the Lake configuration of {root} declares no library")
        libraries.append(LeanLibrary(name=package, src_dir=package_src.resolve(), roots=(package,)))
    return tuple(libraries)


def module_of(path: Path, libraries: tuple[LeanLibrary, ...]) -> str | None:
    """Return the Lean module name of a source file, or ``None`` if no library builds it.

    Lake builds only the modules a library's roots and globs make buildable, not
    every file under its srcDir, so a stray file there has no module.
    """

    resolved = path.resolve()
    if resolved.suffix != ".lean":
        return None
    held = [lib for lib in libraries if resolved != lib.src_dir and resolved.is_relative_to(lib.src_dir)]
    for library in sorted(held, key=lambda lib: len(lib.src_dir.parts), reverse=True):
        module = ".".join(resolved.relative_to(library.src_dir).with_suffix("").parts)
        if builds(library, module):
            return module
    return None


def builds(library: LeanLibrary, module: str) -> bool:
    """Whether Lake builds ``module`` for ``library``, as ``LeanLibConfig.isBuildableModule`` decides.

    Lake finds, imports and builds a module by that rule, not by ``isLocalModule``:
    a glob matches the module, or a root prefixes it and a glob matches that root.
    Without ``globs``, each root is its own glob.
    """

    globs = library.roots if library.globs is None else library.globs

    def globbed(name: str) -> bool:
        for glob in globs:
            base, mode = (glob[:-2], glob[-1]) if glob.endswith((".*", ".+")) else (glob, "")
            if (name == base and mode != "+") or (mode and name.startswith(f"{base}.")):
                return True
        return False

    return globbed(module) or any(
        (module == root or module.startswith(f"{root}.")) and globbed(root) for root in library.roots
    )


def _read(path: Path) -> bytes | None:
    """A regular file's bytes, or None when it is missing: never one reached through a symbolic link, nor a FIFO or
    other special file, nor one over :data:`_LIMIT` bytes. The file is read twice, through a descriptor checked to be
    the regular file the path named, and the two reads must agree, so a file replaced or rewritten meanwhile is
    refused."""

    first = _read_once(path)
    second = _read_once(path)
    if first != second:
        raise LakeConfigError(f"changed while it was read: {path}")
    return None if first is None else first[1]


def _read_once(path: Path) -> tuple[tuple[int, int], bytes] | None:
    """The file's identity and bytes, or None when it is missing."""

    try:
        named = os.lstat(path)
    except FileNotFoundError:
        return None
    except OSError as error:
        raise LakeConfigError(f"cannot read {path}: {error}") from error
    if not stat.S_ISREG(named.st_mode):
        raise LakeConfigError(f"not a regular file: {path}")
    # Never follows a link, and never waits on a FIFO put there since.
    flags = os.O_RDONLY
    for name in ("O_NOFOLLOW", "O_NONBLOCK", "O_CLOEXEC", "O_BINARY"):
        flags |= getattr(os, name, 0)
    try:
        descriptor = os.open(path, flags)
    except FileNotFoundError:
        return None
    except OSError as error:
        raise LakeConfigError(f"cannot read {path}: {error}") from error
    try:
        opened = os.fstat(descriptor)
        if not stat.S_ISREG(opened.st_mode):
            raise LakeConfigError(f"not a regular file: {path}")
        if (opened.st_dev, opened.st_ino) != (named.st_dev, named.st_ino):
            raise LakeConfigError(f"changed while it was read: {path}")
        chunks: list[bytes] = []
        size = 0
        while block := os.read(descriptor, 64 * 1024):
            size += len(block)
            if size > _LIMIT:
                raise LakeConfigError(f"over the {_LIMIT}-byte limit: {path}")
            chunks.append(block)
    except OSError as error:
        raise LakeConfigError(f"cannot read {path}: {error}") from error
    finally:
        os.close(descriptor)
    return (opened.st_dev, opened.st_ino), b"".join(chunks)


__all__ = ["LakeConfigError", "LeanLibrary", "builds", "lean_libraries", "module_of"]
