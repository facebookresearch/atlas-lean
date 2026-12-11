#!/usr/bin/env python3
"""Build a kernel-trust probe from the root package's packed ILean artifacts.

The verify workflow's audit job runs this on a runner that never built the
project. ``--refuse-symlinks`` first refuses every symbolic link the commit
tracks; ``--remove-lake-state`` and ``--remove-root-sources`` delete from the
checkout the Lake state the commit tracks and the root package's Lean files,
so Lake reads no state the commit supplies and no root module can compile
there; ``--dependencies`` names the modules outside the root package that it
imports, for Lake to build there; and ``--unpack DIR`` writes each root
module's ``.olean`` files from the compile job's archive under ``DIR``, at the
module's own path, and nothing else from it. A pull request's compile job may
start from main's build: ``--restore-build`` writes main's archive into the
build directory, and after ``lake build``, ``--prune-build`` keeps only the
modules this build fetched.

The CI audit's user-facing contract, its status lines and its error messages
are in Autoform's open-statements reference. What follows is how the probe this
script writes reaches its verdict.

A ``sorry`` is accepted only inside the proof of a theorem an open article's
``lean:`` names. Lean-generated auxiliaries count as helpers, so a ``sorry``
in them fails: a ``where`` clause becomes ``T.aux``, well-founded recursion
over two or more arguments moves the ``decreasing_by`` proof into
``T._unary``, and structural recursion through a ``mutual`` block compiles
the bodies into ``T._f``. Recursion can move a ``sorry`` case into such an
auxiliary, which is why the whole proof must be ``sorry``.

Both audits replay every root-package declaration through the kernel on top of
a fresh import of the modules outside the root package, because the build's
``.olean`` files can hold anything and a root ``run_cmd`` can add a
declaration with kernel checking off. The replay runs only once every other
check has passed: replaying a declaration that reaches ``Lean.reduceBool`` or
``Lean.reduceNat`` runs compiled project code, and the axiom check rejects
every such declaration first, since both depend on ``Lean.trustCompiler``.
On a pull request the replay skips the root modules that a record of the last
full replay on main covers: a module whose ``.olean`` digest, root imports,
uses (the other root modules declaring a name it refers to) and pinned shared
names are the record's, whose imports and uses the record covers too, and
whose dependencies, toolchain and helper have the record's digest. A name two
modules declare is covered in both or neither, and never in a module whose copy
is not the one the build keeps, since a full replay checks only that one. Each
run prints its own record; main's audit job uploads it.

A declaration is the root package's when the first module, in import order,
that declares it as a constant is a root module. Every module the probe loads
has a plain name, and every one loaded from the root package's build is a root
module whose constant names match its constants.

For every computable recursive definition, structural, well-founded, or
``partial``, Lean adds a partial copy ``NAME._unsafe_rec`` for the compiler to
run. The audits skip these copies: the kernel refuses a safe declaration that
refers to one, and the kernel replay skips them too, so it refuses such a
declaration added with kernel checking off. A ``lean:`` name that is one is
still refused.

The probe's header imports only the toolchain's Lean. It loads the
root-package modules as data, with the toolchain's library first on the search
path and no environment extensions, so no ``initialize`` block runs and no
project instance, macro, or elaborator applies to the probe's own code. It
finds each declaration's axioms by walking types and values itself, not from
the axiom tables the ``.olean`` files store, and counts a name no module
declares as an axiom, which fails. The walk takes a mutual inductive block as
one node, so each type and constructor of the block gets the axioms of the
whole block. The probe imports the toolchain's ``Init`` along with the build,
so a core name the build declares itself, such as ``propext``, cannot pass the
axiom allowlist, which compares names: a differing declaration fails to load,
and an identical copy of a theorem or of a Prop-valued axiom is merged with the
toolchain's own constant. Lean lets a theorem stand in for another module's
axiom of the same name and type, which the module system relies on, so a
theorem restating an axiom such as ``Lean.trustCompiler``, whose type is
``True``, is refused. A root module whose first component names an entry of
the toolchain's library, such as ``Lean.Hack``, would be looked up there,
where it fails to load or a toolchain module of the same name stands in for
it, so it is refused. Lean loads a module from the first search-path entry
that holds its first component, and Lake lists dependency libraries before the
root package's, so a dependency library that also provides a root module's
first component could stand in for the root package's files; that is refused
too. ``LEAN_ABORT_ON_PANIC=1`` makes a panic stop the probe instead of letting
it continue with a default value, and the workflow requires the success line
as the last line, so a probe that stops early fails even when it exits 0.
"""

from __future__ import annotations

import hashlib
import json
import os
import posixpath
import re
import shutil
import sys
import tarfile
import unicodedata
from collections.abc import Iterable
from pathlib import Path, PurePosixPath
from typing import NamedTuple

_MAX_ILEAN_BYTES = 16 * 1024 * 1024
_MAX_RECORD_BYTES = 64 * 1024 * 1024
_RECORD_FORMAT = 1
# A module's .olean, and the two parts Lean also loads for a module-system file.
_OLEAN_PARTS = (".olean", ".olean.server", ".olean.private")
_TOP_LEVEL_NAME = re.compile(r'^name\s*=\s*("(?:[^"\\]|\\.)*")\s*(?:#.*)?$')
_REQUIRE_PATH = re.compile(r'^path\s*=\s*("(?:[^"\\]|\\.)*")$')
_ASSUMPTIONS_SCHEMA = "autoform-assumptions/v1"
#: The contract states of an article a Batteries wanted placeholder may back:
#: neither its proof nor, for a definition, its statement is formalized, which is
#: what a wanted command defers. Every other state is refused, a `mathlib` one or
#: one this helper does not know included; `autoform audit`'s lean-target-wanted
#: refuses the proved and Mathlib ones too.
_WANTED_STATES = frozenset({"can_prove", "can_state", "not_ready", "planned", "stated"})
_DECLARATION_NAME_PART = r"«([^»]*)»|([^.\s«»]+)"
_DECLARATION_NAME = re.compile(
    rf"(?:{_DECLARATION_NAME_PART})(?:\.(?:{_DECLARATION_NAME_PART}))*"
)


class AuditInputError(ValueError):
    """The root package configuration or artifacts are not safe to audit."""


def root_package_from_config(config: Path) -> str:
    """Read the root package name from Lake's evaluated TOML configuration.

    ``lake translate-config toml`` resolves either supported manifest language
    and writes the package-level ``name`` before any target tables. Keep this
    parser deliberately narrow: an unexpected translation must stop the audit,
    not select a dependency or target name later in the document.
    """

    try:
        lines = config.read_text(encoding="utf-8").splitlines()
    except (OSError, UnicodeError) as exc:
        raise AuditInputError(f"cannot read evaluated Lake configuration: {exc}") from exc
    names: list[str] = []
    for line in lines:
        stripped = line.strip()
        if stripped.startswith("["):
            break
        match = _TOP_LEVEL_NAME.fullmatch(stripped)
        if match is None:
            continue
        try:
            name = json.loads(match.group(1))
        except json.JSONDecodeError as exc:
            raise AuditInputError("evaluated Lake configuration has an invalid package name") from exc
        if not isinstance(name, str) or not name or any(character.isspace() for character in name):
            raise AuditInputError("evaluated Lake configuration has an invalid package name")
        names.append(name)
    if len(names) != 1:
        raise AuditInputError("evaluated Lake configuration must define exactly one root package name")
    return names[0]


def blueprint_policy(blueprint: Path) -> str:
    """Return ``allowed`` or ``forbidden``: may theorems keep a ``sorry`` proof?

    Only ``roadmap/README.md`` sets the policy, in its frontmatter. This reads
    that one key the way the CLI's frontmatter parser does. A reading that
    differs from the CLI fails safe: ``forbidden`` runs the strict audit, and a
    wrong ``allowed`` meets an assumption contract that refuses it.
    """

    path = blueprint / "roadmap" / "README.md"
    try:
        lines = path.read_bytes().decode("utf-8").splitlines()
    except FileNotFoundError:
        return "forbidden"
    except (OSError, UnicodeError) as exc:
        raise AuditInputError(f"cannot read {path}: {exc}") from exc
    if not lines or lines[0].strip() != "---":
        return "forbidden"
    end = next((index for index in range(1, len(lines)) if lines[index].strip() == "---"), None)
    if end is None:
        raise AuditInputError(f"{path}: unterminated frontmatter")
    policy: str | None = None
    for line in lines[1:end]:
        stripped = line.strip()
        if not stripped or stripped.startswith("#") or ":" not in stripped:
            continue
        key, value = (part.strip() for part in stripped.split(":", 1))
        if key != "open_statements":
            continue
        if policy is not None:
            raise AuditInputError(f"{path}: duplicate frontmatter key 'open_statements'")
        if len(value) >= 2 and value[0] == value[-1] and value[0] in {'"', "'"}:
            value = value[1:-1]
        if not value:
            raise AuditInputError(f"{path}: empty frontmatter value for 'open_statements'")
        policy = value.casefold()
        if policy not in {"allowed", "forbidden"}:
            raise AuditInputError(f"{path}: 'open_statements' accepts allowed or forbidden")
    return policy or "forbidden"


class _Archive(NamedTuple):
    """What the checks proved about a root-package build archive."""

    #: Each module, with the archive path its members share, extension left off.
    modules: dict[str, str]
    #: The archive path of every ``.olean``, ``.olean.server`` and ``.olean.private`` member.
    olean_parts: frozenset[str]
    #: Each module a listed module imports, with the first ILean that names it.
    imports: dict[str, str]


def modules_from_archive(archive: Path, root_package: str, unpack: Path | None = None) -> tuple[str, ...]:
    """Return modules proven to be built as part of *root_package*.

    With *unpack*, each module's ``.olean`` and the ``.olean.server`` and
    ``.olean.private`` parts beside it are then written under that directory,
    at the path of the module its ILean names, and nothing else is. The audit
    job loads the root package from there, on a runner that never built it.
    Writing them takes a second pass over the archive, which may hold a
    module's files before its ILean.
    """

    checked = _check_archive(archive, root_package)
    if unpack is not None:
        _unpack_modules(archive, checked, unpack)
    return tuple(sorted(checked.modules))


def _check_archive(archive: Path, root_package: str) -> _Archive:
    """Check a root-package build archive, reading it once.

    The archive is read in its own order, keeping each ILean and trace member's
    bytes as it passes; the checks then run on those bytes in sorted order. A
    gzip stream cannot seek back, so reading members out of archive order would
    decompress it again from the start for each one. Every OLean needs its
    ILean, and every ILean sits at its module's path under the one directory
    ``lake pack`` puts the package's library in: a module left off the list, or
    one whose ILean names another module, would load as a dependency, outside
    the root scan and the kernel replay. A part with no ``.olean`` of its own is
    refused too.
    """

    if not root_package or any(character.isspace() for character in root_package):
        raise AuditInputError("root package name is empty or malformed")
    modules: dict[str, str] = {}
    imports: dict[str, str] = {}
    members: dict[str, tarfile.TarInfo] = {}
    contents: dict[str, bytes | None] = {}
    try:
        packed = tarfile.open(archive, mode="r|*")
    except (OSError, tarfile.TarError) as exc:
        raise AuditInputError(f"cannot read root-package build archive: {exc}") from exc

    with packed:
        for member in packed:
            if not member.name.endswith((".ilean", ".trace", *_OLEAN_PARTS)):
                continue
            display_path = "/".join(_safe_member_parts(member.name))
            if display_path in members:
                raise AuditInputError(f"duplicate build archive member: {display_path}")
            if not member.isfile():
                raise AuditInputError(f"build archive member is not a regular file: {display_path}")
            members[display_path] = member
            # An oversized ILean is not read: it is refused below, after every
            # member's own checks.
            if display_path.endswith(".trace") or (
                display_path.endswith(".ilean") and member.size <= _MAX_ILEAN_BYTES
            ):
                source = packed.extractfile(member)
                contents[display_path] = None if source is None else source.read()

    library: tuple[str, ...] | None = None
    for display_path, member in sorted(members.items()):
        if not display_path.endswith(".ilean"):
            continue
        if member.size > _MAX_ILEAN_BYTES:
            raise AuditInputError(f"ILean archive member is unexpectedly large: {display_path}")
        metadata = _read_json(contents[display_path], "ILean", display_path)
        parts = PurePosixPath(display_path).parts
        module, directory, imported = _module_from_metadata(metadata, parts, display_path)
        stem = display_path[: -len(".ilean")]
        olean_path = f"{stem}.olean"
        trace_path = f"{stem}.trace"
        if olean_path not in members:
            raise AuditInputError(f"ILean artifact has no matching OLean: {display_path}")
        if trace_path not in members:
            raise AuditInputError(f"ILean artifact has no matching Lake trace: {display_path}")
        trace = _read_json(contents[trace_path], "Lake trace", trace_path)
        _validate_trace(trace, module, root_package, trace_path)
        previous = modules.get(module)
        if previous is not None:
            raise AuditInputError(
                f"module {module!r} has duplicate ILean artifacts: {previous}.ilean and {display_path}"
            )
        if library is None:
            library = directory
        elif directory != library:
            raise AuditInputError(
                f"ILean module {module!r} is not under {'/'.join(library) or 'the archive root'}, "
                f"the library directory of the archive's other ILeans: {display_path}"
            )
        modules[module] = stem
        for name in imported:
            imports.setdefault(name, display_path)

    for display_path in sorted(members):
        if display_path.endswith(".olean") and f"{display_path[: -len('.olean')]}.ilean" not in members:
            raise AuditInputError(f"OLean artifact has no matching ILean: {display_path}")
        for part in _OLEAN_PARTS[1:]:
            if display_path.endswith(part) and f"{display_path[: -len(part)]}.olean" not in members:
                raise AuditInputError(f"OLean part has no matching OLean: {display_path}")

    if not modules:
        raise AuditInputError("root-package build archive contains no ILean artifacts")
    olean_parts = frozenset(path for path in members if path.endswith(_OLEAN_PARTS))
    return _Archive(modules, olean_parts, imports)


def _unpack_modules(archive: Path, checked: _Archive, unpack: Path) -> None:
    targets: dict[str, Path] = {}
    for module, stem in checked.modules.items():
        module_parts = _module_parts(module, f"{stem}.ilean")
        for suffix in _OLEAN_PARTS:
            if f"{stem}{suffix}" in checked.olean_parts:
                targets[f"{stem}{suffix}"] = unpack.joinpath(*module_parts[:-1], f"{module_parts[-1]}{suffix}")
    written: set[str] = set()
    try:
        packed = tarfile.open(archive, mode="r|*")
    except (OSError, tarfile.TarError) as exc:
        raise AuditInputError(f"cannot read root-package build archive: {exc}") from exc
    with packed:
        for member in packed:
            if not member.name.endswith(_OLEAN_PARTS):
                continue
            display_path = "/".join(_safe_member_parts(member.name))
            target = targets.get(display_path)
            if target is None or display_path in written or not member.isfile():
                raise AuditInputError(f"build archive changed while it was read: {display_path}")
            _unpack_member(packed, member, target)
            written.add(display_path)
    if written != set(targets):
        raise AuditInputError("build archive changed while it was read")


def _unpack_member(packed: tarfile.TarFile, member: tarfile.TarInfo, target: Path) -> None:
    source = packed.extractfile(member)
    if source is None:
        raise AuditInputError(f"cannot read build archive member: {member.name}")
    target.parent.mkdir(parents=True, exist_ok=True)
    # Exclusive creation: no member replaces a file, and none writes through a link.
    with source, target.open("xb") as written:
        shutil.copyfileobj(source, written, 1024 * 1024)


# A pull request's compile job may start from main's: ``--restore-build`` writes main's archive into the empty
# build directory, and ``--prune-build`` then keeps only the modules this build fetched.
#: A pair no module owns, which Lake must leave without a ``.hash`` file.
_CANARY = ("lib", "lean", "autoform-reuse-canary")
#: The files of a module in Lake's library directory, by suffix after the module's file name.
_LIBRARY_SUFFIXES = (*_OLEAN_PARTS, ".ilean", ".ir", ".ir.sig", ".trace", ".ir.trace")
#: Its files in Lake's ``ir`` directory.
_IR_SUFFIXES = (".c", ".c.o", ".c.o.export", ".c.o.noexport", ".bc", ".bc.o")
#: A Lake artifact hash, as its ``.hash`` files and a trace's output descriptions write it.
_LAKE_HASH = re.compile(r"[0-9a-f]{16}")


class ReuseRefused(AuditInputError):
    """Main's build can't be reused as it is, so the compile job builds from scratch."""


def restore_build(archive: Path, build_dir: Path) -> int:
    """Write main's build *archive* into *build_dir*, which must not exist, and return the files written.

    Every member must be a regular file or a directory at a safe relative path, and no file is written twice.
    Lake's ``.hash`` files are left out: without them Lake hashes the restored bytes itself, and writes one for each
    artifact of every module it fetches, so ``prune_build`` can tell those modules from the rest. A canary pair no
    module owns goes in too, for ``prune_build`` to check that Lake marks nothing else.
    """

    build_dir.mkdir(parents=True, exist_ok=False)
    written: set[str] = set()
    try:
        packed = tarfile.open(archive, mode="r|*")
    except (OSError, tarfile.TarError) as exc:
        raise AuditInputError(f"cannot read main's build archive: {exc}") from exc
    try:
        with packed:
            for member in packed:
                if member.isdir():
                    continue
                parts = _safe_member_parts(member.name)
                display_path = "/".join(parts)
                if not member.isfile():
                    raise AuditInputError(f"build archive member is not a regular file: {display_path}")
                if display_path in written:
                    raise AuditInputError(f"duplicate build archive member: {display_path}")
                written.add(display_path)
                if not display_path.endswith(".hash"):
                    target = build_dir.joinpath(*parts)
                    _unpack_member(packed, member, target)
                    if member.mode & 0o111:
                        # An executable Lake reuses, as a tool a build step runs, keeps its execute bits.
                        target.chmod(0o755)
    except tarfile.TarError as exc:
        raise AuditInputError(f"cannot read main's build archive: {exc}") from exc
    canary = build_dir.joinpath(*_CANARY)
    canary.parent.mkdir(parents=True, exist_ok=True)
    for suffix in (".olean", ".ilean"):
        canary.with_name(canary.name + suffix).touch(exist_ok=False)
    return sum(1 for path in written if not path.endswith(".hash"))


def prune_build(build_dir: Path) -> tuple[str, ...]:
    """Remove each module of a restored build that ``lake build`` did not fetch, and return their paths.

    Lake writes a ``.hash`` file beside each artifact of every module it fetches, rebuilt or reused, and none
    beside an artifact it never reads. A module with neither its ``.olean`` nor its ``.ilean`` marked was deleted,
    renamed or left unimported since main's build; its files are removed, so the archive holds the modules a build
    from scratch would. Raises :class:`ReuseRefused` where the marks can't be trusted: the canary is marked, a
    module is half marked, or a kept module's trace is synthetic, missing, or names other bytes than its fresh
    hashes, as a damaged file would.
    """

    canary = build_dir.joinpath(*_CANARY)
    canary_files = [canary.with_name(canary.name + suffix) for suffix in (".olean", ".ilean")]
    if any(Path(f"{path}.hash").exists() for path in canary_files):
        raise ReuseRefused("Lake marked files no module owns")
    for path in canary_files:
        path.unlink(missing_ok=True)

    stems: dict[Path, tuple[bool, bool]] = {}
    for path in sorted(build_dir.rglob("*")):
        if path.is_file() and not path.is_symlink() and path.suffix in {".olean", ".ilean"}:
            stem = path.with_suffix("")
            olean, ilean = stems.get(stem, (False, False))
            marked = Path(f"{path}.hash").is_file()
            stems[stem] = (olean or (path.suffix == ".olean" and marked), ilean or (path.suffix == ".ilean" and marked))
    library = build_dir / "lib" / "lean"
    removed: list[str] = []
    for stem, (olean, ilean) in stems.items():
        if olean and ilean:
            _check_reused_module(stem)
        elif olean or ilean:
            raise ReuseRefused(f"Lake marked only one of the .olean and .ilean of {stem.relative_to(build_dir)}")
        else:
            _remove_module_files(stem, _LIBRARY_SUFFIXES)
            if stem.is_relative_to(library):
                _remove_module_files(build_dir / "ir" / stem.relative_to(library), _IR_SUFFIXES)
            removed.append(str(stem.relative_to(build_dir)))
    return tuple(removed)


def _remove_module_files(stem: Path, suffixes: tuple[str, ...]) -> None:
    for suffix in suffixes:
        for extra in ("", ".hash", ".nobuild"):
            path = stem.with_name(f"{stem.name}{suffix}{extra}")
            if path.is_file() or path.is_symlink():
                path.unlink()


def _check_reused_module(stem: Path) -> None:
    """Refuse a kept module whose trace isn't a build's, or names other bytes than Lake just hashed."""

    trace_path = stem.with_name(f"{stem.name}.trace")
    try:
        trace = json.loads(trace_path.read_text(encoding="utf-8"))
    except (OSError, UnicodeError, ValueError) as exc:
        raise ReuseRefused(f"cannot read the Lake trace of a kept module: {trace_path.name}: {exc}") from exc
    outputs = trace.get("outputs") if isinstance(trace, dict) else None
    if not isinstance(trace, dict) or trace.get("synthetic") is not False or not isinstance(outputs, dict):
        raise ReuseRefused(f"a kept module has a Lake trace no build wrote: {trace_path.name}")
    oleans = outputs.get("o")
    # The trace describes each part of the module's .olean, in order, and its .ilean, as "<hash>.<extension>".
    described: dict[str, object] = {".ilean": outputs.get("i")}
    for descr in oleans if isinstance(oleans, list) else []:
        suffix = next((part for part in reversed(_OLEAN_PARTS) if isinstance(descr, str) and descr.endswith(part)), None)
        if suffix is None or suffix in described:
            raise ReuseRefused(f"a kept module's Lake trace describes its .olean files unexpectedly: {trace_path.name}")
        described[suffix] = descr
    on_disk = {part for part in _OLEAN_PARTS if stem.with_name(f"{stem.name}{part}").is_file()}
    if ".olean" not in described or set(described) - {".ilean"} != on_disk:
        raise ReuseRefused(f"a kept module's Lake trace describes other .olean files than it has: {trace_path.name}")
    for suffix, descr in described.items():
        hash_text = descr[: -len(suffix)] if isinstance(descr, str) and descr.endswith(suffix) else None
        if hash_text is None or not _LAKE_HASH.fullmatch(hash_text):
            raise ReuseRefused(f"a kept module's Lake trace describes no {suffix} hash: {trace_path.name}")
        try:
            fresh = stem.with_name(f"{stem.name}{suffix}.hash").read_text(encoding="utf-8").strip()
        except (OSError, UnicodeError) as exc:
            raise ReuseRefused(f"cannot read a kept module's .hash file: {stem.name}{suffix}.hash") from exc
        if hash_text != fresh:
            raise ReuseRefused(f"the bytes of {stem.name}{suffix} differ from those its Lake trace describes")


def dependency_targets(archive: Path, root_package: str, lean_libdir: Path) -> tuple[str, ...]:
    """The Lake targets that build each module outside the root package it imports.

    One ``+MODULE`` for every module the archive's ILeans import, except the
    root modules themselves and the toolchain's own, whose first component is
    an entry of *lean_libdir*. Lake builds each from its own package, a module
    Mathlib's cache leaves out or no package builds by default included. The
    audit job refuses the commit's symbolic links and deletes the root
    package's Lean files first, so a name here that resolves into the root
    package fails to build instead of compiling there.
    """

    checked = _check_archive(archive, root_package)
    roots = {_module_parts(module, f"{stem}.ilean") for module, stem in checked.modules.items()}
    targets: set[str] = set()
    for name, display_path in checked.imports.items():
        parts = _module_parts(name, display_path)
        if parts in roots or (lean_libdir / parts[0]).is_dir() or (lean_libdir / f"{parts[0]}.olean").is_file():
            continue
        # Lake reads each part of a `+MODULE` target as an identifier, and the
        # workflow splits the list at whitespace.
        if not all(_target_part(part) for part in parts):
            raise AuditInputError(f"imported module {name!r} cannot be named as a Lake target: {display_path}")
        targets.add("+" + ".".join(parts))
    return tuple(sorted(targets))


def _target_part(part: str) -> bool:
    """Whether *part* is an identifier, as a part of a ``+MODULE`` target must be."""

    return bool(part) and (part[0].isalpha() or part[0] == "_") and all(
        character.isalnum() or character in "_'" for character in part
    )


def refuse_symlinks(entries: Iterable[str]) -> int:
    """Refuse every symbolic link the commit tracks.

    *entries* are the checkout's ``git ls-files -s`` records. Returns how many
    entries it read.
    """

    count = 0
    for entry in entries:
        fields, tab, name = entry.partition("\t")
        if not tab or len(fields.split(" ")) != 3:
            raise AuditInputError(f"not a git ls-files -s record: {entry!r}")
        if fields.startswith("120000 "):
            raise AuditInputError(
                "the commit tracks a symbolic link, which the audit refuses; "
                f"commit the file it points to instead: {name!r}"
            )
        count += 1
    return count


def remove_root_sources(paths: Iterable[str], config: Path) -> int:
    """Delete each listed Lean file but the root ``lakefile.lean`` and dependencies' files.

    *paths* are the checkout's tracked ``.lean`` files, relative to its root.
    The audit job does this before Lake builds anything, so no root module can
    compile on its runner: a target that resolves into the root package fails
    instead, whatever named it. A path dependency that *config*, Lake's
    evaluated configuration of the root package, requires from inside the
    repository keeps its files, and Lake builds it there like any other. The
    requires come from the configuration, not from ``lake-manifest.json``.
    Returns how many it deleted.
    """

    kept = path_requires(config)
    removed = 0
    for name in paths:
        path = PurePosixPath(name)
        if path == PurePosixPath("lakefile.lean") or any(directory in path.parents for directory in kept):
            continue
        removed += _unlink(name)
    return removed


def path_requires(config: Path) -> tuple[PurePosixPath, ...]:
    """The directories inside the repository that the root package requires path dependencies from.

    *config* is ``lake translate-config toml``'s output, which writes each
    require as a ``[[require]]`` table of ``key = value`` lines, a path one with
    ``path``. A require from the repository itself is refused.
    """

    try:
        lines = config.read_text(encoding="utf-8").splitlines()
    except (OSError, UnicodeError) as exc:
        raise AuditInputError(f"cannot read evaluated Lake configuration: {exc}") from exc
    paths: list[str] = []
    in_require = False
    for line in lines:
        stripped = line.strip()
        if stripped.startswith("["):
            in_require = stripped == "[[require]]"
            continue
        match = _REQUIRE_PATH.fullmatch(stripped) if in_require else None
        if match is None:
            continue
        try:
            path = json.loads(match.group(1))
        except json.JSONDecodeError as exc:
            raise AuditInputError("evaluated Lake configuration has an invalid require path") from exc
        if not isinstance(path, str) or not path:
            raise AuditInputError("evaluated Lake configuration has an invalid require path")
        paths.append(path)
    directories: list[PurePosixPath] = []
    for path in paths:
        normalized = PurePosixPath(posixpath.normpath(path))
        if normalized == PurePosixPath("."):
            raise AuditInputError("the root package requires a path dependency at the repository itself")
        # Git tracks nothing outside the repository.
        if not normalized.is_absolute() and normalized.parts[:1] != ("..",):
            directories.append(normalized)
    return tuple(directories)


def remove_lake_state(paths: Iterable[str], manifest: Path) -> int:
    """Delete each listed file under a ``.lake`` directory or the packages directory.

    *paths* are the checkout's tracked files, relative to its root; the audit
    job does this before it runs Lake. *manifest*, the root package's
    ``lake-manifest.json``, names the packages directory; without one, only
    files under ``.lake`` directories go. If a path dependency of the root
    package lies there, and a file that would go is in it or on its path, the
    manifest is refused before anything is deleted. Returns how many it
    deleted.
    """

    packages = _packages_directory(manifest)
    doomed: list[str] = []
    for name in paths:
        path = PurePosixPath(name)
        # A file tracked at the packages directory or one of its parents goes
        # too.
        on_packages_path = packages is not None and (
            path == packages or path in packages.parents or packages in path.parents
        )
        if ".lake" in path.parts or on_packages_path:
            doomed.append(name)
    for directory in _path_dependencies(manifest):
        in_packages = packages is not None and (directory == packages or packages in directory.parents)
        if ".lake" not in directory.parts and not in_packages:
            continue
        for name in doomed:
            path = PurePosixPath(name)
            if path == directory or path in directory.parents or directory in path.parents:
                raise AuditInputError(
                    f"Lake manifest's path dependency {directory} is under .lake or packagesDir, "
                    f"where the audit would delete {name}: {manifest}"
                )
    return sum(_unlink(name) for name in doomed)


def _unlink(name: str) -> int:
    try:
        Path(name).unlink()
    except FileNotFoundError:
        return 0
    except OSError as exc:
        raise AuditInputError(f"cannot delete {name}: {exc}") from exc
    return 1


def _packages_directory(manifest: Path) -> PurePosixPath | None:
    """The manifest's packages directory when it is inside the repository and not under ``.lake``."""

    if not manifest.exists():
        return None
    data = _read_json(_read_bytes(manifest), "Lake manifest", str(manifest))
    directory = data.get("packagesDir", ".lake/packages") if isinstance(data, dict) else None
    if not isinstance(directory, str) or not directory:
        raise AuditInputError(f"Lake manifest has no valid packagesDir: {manifest}")
    normalized = PurePosixPath(posixpath.normpath(directory))
    if normalized == PurePosixPath("."):
        raise AuditInputError(f"Lake manifest's packagesDir is the repository itself: {manifest}")
    # Git tracks nothing outside the repository, and `.lake` goes in any case.
    if normalized.is_absolute() or normalized.parts[:1] == ("..",) or ".lake" in normalized.parts:
        return None
    return normalized


def _path_dependencies(manifest: Path) -> tuple[PurePosixPath, ...]:
    """The directories inside the repository of the manifest's path dependencies the root package requires itself.

    Lake marks every other package inherited and records its directory under
    the package that requires it; under ``.lake`` or the packages directory,
    that is normally a git dependency's checkout, which Lake clones again.
    """

    if not manifest.exists():
        return ()
    data = _read_json(_read_bytes(manifest), "Lake manifest", str(manifest))
    packages = data.get("packages") if isinstance(data, dict) else None
    if not isinstance(packages, list):
        raise AuditInputError(f"Lake manifest has no packages list: {manifest}")
    directories: list[PurePosixPath] = []
    for package in packages:
        if not isinstance(package, dict):
            raise AuditInputError(f"Lake manifest has an invalid package entry: {manifest}")
        if package.get("type") != "path" or package.get("inherited") is not False:
            continue
        directory = package.get("dir")
        if not isinstance(directory, str) or not directory:
            raise AuditInputError(f"Lake manifest has a path dependency without a directory: {manifest}")
        normalized = PurePosixPath(posixpath.normpath(directory))
        # Git tracks nothing outside the repository.
        if not normalized.is_absolute() and normalized.parts[:1] != ("..",):
            directories.append(normalized)
    return tuple(directories)


def _paths_on_stdin() -> list[str]:
    # `git ls-files -z` ends each path with a NUL byte and quotes none of them.
    return [os.fsdecode(raw) for raw in sys.stdin.buffer.read().split(b"\0") if raw]


def _refuse_symlinks_listed_on_stdin() -> str:
    return f"no symbolic link among {refuse_symlinks(_paths_on_stdin())} tracked file(s)"


def _remove_root_sources_listed_on_stdin(config: Path) -> str:
    return f"removed {remove_root_sources(_paths_on_stdin(), config)} Lean file(s) of the root package"


def _remove_lake_state_listed_on_stdin(manifest: Path) -> str:
    return f"removed {remove_lake_state(_paths_on_stdin(), manifest)} tracked file(s) of Lake's state"


def _read_bytes(path: Path) -> bytes:
    try:
        return path.read_bytes()
    except OSError as exc:
        raise AuditInputError(f"cannot read {path}: {exc}") from exc


def _read_json(content: bytes | None, kind: str, display_path: str) -> object:
    if content is None:
        raise AuditInputError(f"cannot read {kind} archive member: {display_path}")
    try:
        return json.loads(content.decode("utf-8"))
    except (UnicodeError, json.JSONDecodeError) as exc:
        raise AuditInputError(f"malformed {kind} metadata in {display_path}: {exc}") from exc


def _validate_trace(trace: object, module: str, root_package: str, display_path: str) -> None:
    if not isinstance(trace, dict) or trace.get("synthetic") is not False:
        raise AuditInputError(f"invalid Lake trace metadata: {display_path}")
    strings = set(_json_strings(trace))
    if f"Module.name: {module}" not in strings:
        raise AuditInputError(f"Lake trace does not identify module {module!r}: {display_path}")
    if f"Package.id?: (some {root_package})" not in strings:
        raise AuditInputError(
            f"Lake trace does not identify root package {root_package!r}: {display_path}"
        )


def _json_strings(value: object):
    if isinstance(value, str):
        yield value
    elif isinstance(value, list):
        for item in value:
            yield from _json_strings(item)
    elif isinstance(value, dict):
        for key, item in value.items():
            yield from _json_strings(key)
            yield from _json_strings(item)


def _safe_member_parts(name: str) -> tuple[str, ...]:
    path = PurePosixPath(name)
    parts = path.parts
    while parts and parts[0] == ".":
        parts = parts[1:]
    if path.is_absolute() or not parts or any(part in {"", ".", ".."} for part in parts):
        raise AuditInputError(f"unsafe ILean archive member path: {name!r}")
    return parts


def _module_from_metadata(
    metadata: object, parts: tuple[str, ...], display_path: str
) -> tuple[str, tuple[str, ...], tuple[str, ...]]:
    """The module an ILean names, the directory its path holds it in, and its imports."""

    if not isinstance(metadata, dict):
        raise AuditInputError(f"ILean metadata is not an object: {display_path}")
    module = metadata.get("module")
    if not isinstance(module, str):
        raise AuditInputError(f"ILean metadata has an invalid module name: {display_path}")
    module_parts = _module_parts(module, display_path)
    if not isinstance(metadata.get("version"), int):
        raise AuditInputError(f"ILean metadata has no integer version: {display_path}")
    for field in ("decls", "references"):
        if not isinstance(metadata.get(field), dict):
            raise AuditInputError(f"ILean metadata has an invalid {field} field: {display_path}")
    imported = metadata.get("directImports")
    if not isinstance(imported, list):
        raise AuditInputError(f"ILean metadata has an invalid directImports field: {display_path}")
    # Lean writes each import as [module, isPrivate, isAll, isMeta].
    names = tuple(entry[0] if isinstance(entry, list) and entry else entry for entry in imported)
    if not all(isinstance(name, str) for name in names):
        raise AuditInputError(f"ILean metadata has an invalid directImports field: {display_path}")

    expected_suffix = (*module_parts[:-1], f"{module_parts[-1]}.ilean")
    if len(parts) < len(expected_suffix) or parts[-len(expected_suffix) :] != expected_suffix:
        raise AuditInputError(
            f"ILean module {module!r} does not match its archive path: {display_path}"
        )
    return module, parts[: -len(expected_suffix)], names


def _module_parts(module: str, display_path: str) -> tuple[str, ...]:
    """Parse Lake's pretty-printed module name without accepting Lean syntax."""

    parts: list[str] = []
    index = 0
    while index < len(module):
        if module[index] == "«":
            end = module.find("»", index + 1)
            if end < 0:
                raise AuditInputError(f"ILean metadata has an invalid module name: {display_path}")
            part = module[index + 1 : end]
            index = end + 1
        else:
            end = module.find(".", index)
            if end < 0:
                end = len(module)
            part = module[index:end]
            if not part or not (part[0].isalpha() or part[0] == "_"):
                raise AuditInputError(f"ILean metadata has an invalid module name: {display_path}")
            if any(not (character.isalnum() or character in "_'") for character in part):
                raise AuditInputError(f"ILean metadata has an invalid module name: {display_path}")
            index = end
        if (
            not part
            or not _printable(part)
            or any(character in "/\\«»" for character in part)
            or part in {".", ".."}
        ):
            raise AuditInputError(f"ILean metadata has an invalid module name: {display_path}")
        parts.append(part)
        if index == len(module):
            break
        if module[index] != ".":
            raise AuditInputError(f"ILean metadata has an invalid module name: {display_path}")
        index += 1
        if index == len(module):
            raise AuditInputError(f"ILean metadata has an invalid module name: {display_path}")
    if not parts:
        raise AuditInputError(f"ILean metadata has an invalid module name: {display_path}")
    return tuple(parts)


def render_probe(
    modules: tuple[str, ...],
    targets: tuple[ArticleDeclaration, ...] = (),
    replay: dict[str, object] | None = None,
) -> str:
    """Render the Lean program that audits exactly *modules*.

    Each of *targets*, the ``lean:`` names of the strict policy's assumption
    contract, must be a declaration of the build. The root scan covers those in
    the root package; any other gets the same safety and axiom checks. A target
    that names one of Lean's compiled ``_unsafe_rec`` copies is refused. Batteries
    declares a wanted command's placeholder ``private``, so a target that names
    one is found among the root package's placeholders. A target that resolves to
    a placeholder, or to a public alias of one, passes as wanted only when its
    article's state is one a placeholder may back. *replay*, from
    :func:`replay_input`, lets the kernel replay skip the modules a record
    from main covers; without it every root module is replayed.
    """

    if not modules:
        raise AuditInputError("refusing to render an empty kernel-trust audit")
    target_modules = _json_modules(modules)
    # The open probe's technique: one string literal, not a Lean term.
    table = json.dumps(
        [
            [_json_declaration_name(entry.name), entry.article, entry.state, entry.state in _WANTED_STATES]
            for entry in targets
        ],
        ensure_ascii=False,
        separators=(",", ":"),
    )
    target_table = json.dumps(table, ensure_ascii=False)
    return f"{_PROBE}\nrun_cmd autoformAuditStrict {target_modules} {target_table} {_json_replay(replay)}\n"



class ArticleDeclaration(NamedTuple):
    """One ``lean:`` declaration of a stated article, as the contract records it."""

    name: str
    article: str
    is_open: bool
    allowed: tuple[str, ...]
    state: str


def load_assumption_contract(path: Path) -> tuple[ArticleDeclaration, ...]:
    """Read ``autoform work assumptions --json`` output and refuse anything unexpected.

    The Markdown is the only authority on which statements are open: an open
    article's theorems may keep a ``sorry`` proof, and each article's
    declarations may rest only on the open statements its Markdown
    dependencies reach.
    """

    return _read_assumption_contract(path, open_statements=True)


def load_target_contract(path: Path) -> tuple[ArticleDeclaration, ...]:
    """Read the strict policy's ``autoform work assumptions --json`` output.

    The strict audit uses it only for the ``lean:`` targets, each of which must
    be a declaration of the build. A contract that allows open statements,
    marks an article open, or lets one rest on an open statement is refused:
    the strict audit accepts no ``sorry`` and must not read such a contract
    as if it did.
    """

    return _read_assumption_contract(path, open_statements=False)


def _read_assumption_contract(path: Path, *, open_statements: bool) -> tuple[ArticleDeclaration, ...]:
    try:
        contract = json.loads(
            path.read_bytes().decode("utf-8"),
            object_pairs_hook=_unique_keys,
            parse_constant=_reject_json_constant,
        )
    except (OSError, ValueError) as exc:
        raise AuditInputError(f"cannot read the assumption contract: {exc}") from exc
    if not isinstance(contract, dict) or contract.get("schema") != _ASSUMPTIONS_SCHEMA:
        raise AuditInputError(f"the assumption contract is not an {_ASSUMPTIONS_SCHEMA} object")
    if open_statements and contract.get("open_statements") is not True:
        raise AuditInputError(
            "the assumption contract says roadmap/README.md does not allow open statements; "
            "refusing to accept any sorry"
        )
    if not open_statements and contract.get("open_statements") is not False:
        raise AuditInputError(
            "the assumption contract says roadmap/README.md allows open statements; "
            "the strict audit accepts only a contract under the strict policy"
        )
    articles = contract.get("articles")
    if not isinstance(articles, list):
        raise AuditInputError("the assumption contract has no articles list")
    entries: list[ArticleDeclaration] = []
    node_ids: set[str] = set()
    open_owners: dict[str, str] = {}
    proved_owners: dict[str, str] = {}
    for article in articles:
        if not isinstance(article, dict):
            raise AuditInputError("the assumption contract lists an article that is not an object")
        node_id = article.get("id")
        if not isinstance(node_id, str) or not node_id or not _printable(node_id):
            raise AuditInputError(f"the assumption contract lists an invalid article id: {node_id!r}")
        if node_id in node_ids:
            raise AuditInputError(f"the assumption contract lists {node_id} twice")
        node_ids.add(node_id)
        is_open = article.get("open")
        declarations = article.get("declarations")
        allowed = article.get("allowed_open_declarations")
        assumes = article.get("assumes")
        if (
            not isinstance(is_open, bool)
            or not isinstance(declarations, list)
            or not declarations
            or not isinstance(allowed, list)
            or not isinstance(assumes, list)
            or not all(isinstance(assumed, str) for assumed in assumes)
            or not isinstance(article.get("state"), str)
            or not isinstance(article.get("article_id"), (str, type(None)))
        ):
            raise AuditInputError(f"the assumption contract has a malformed entry for {node_id}")
        if not open_statements and (is_open or allowed or assumes):
            raise AuditInputError(
                f"the assumption contract records {node_id} as open or resting on open statements, "
                "which the strict policy does not allow"
            )
        for name in (*declarations, *allowed):
            _declaration_name_parts(name, node_id)
        owners = open_owners if is_open else proved_owners
        for name in declarations:
            owners.setdefault(name, node_id)
        allowed_names = tuple(dict.fromkeys(allowed))
        for name in dict.fromkeys(declarations):
            entries.append(ArticleDeclaration(name, node_id, is_open, allowed_names, article["state"]))
    for name, owner in open_owners.items():
        if name in proved_owners:
            raise AuditInputError(
                f"{name} is an open statement of {owner} but {proved_owners[name]} records it as proved"
            )
    for entry in entries:
        for name in entry.allowed:
            if name not in open_owners:
                raise AuditInputError(
                    f"the assumption contract lets {entry.article} rest on {name}, "
                    "which no open article declares"
                )
    return tuple(entries)


def _unique_keys(pairs: list[tuple[str, object]]) -> dict[str, object]:
    result: dict[str, object] = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate key {key!r}")
        result[key] = value
    return result


def _reject_json_constant(value: str) -> object:
    raise ValueError(f"unsupported JSON constant {value}")


def _printable(text: str) -> bool:
    """Reject control characters and lone surrogates before they reach Lean source."""

    return all(unicodedata.category(character) not in {"Cc", "Cs"} for character in text)


def _declaration_name_parts(name: object, article: str) -> tuple[tuple[str, bool], ...]:
    """Parse a declaration name as the CLI does: guillemets quote one component."""

    if not isinstance(name, str) or not _DECLARATION_NAME.fullmatch(name) or not _printable(name):
        raise AuditInputError(f"{article} names an invalid Lean declaration: {name!r}")
    return tuple(
        (match[1], True) if match[1] is not None else (match[2], False)
        for match in re.finditer(_DECLARATION_NAME_PART, name)
    )


def render_open_probe(
    modules: tuple[str, ...],
    declarations: tuple[ArticleDeclaration, ...],
    replay: dict[str, object] | None = None,
) -> str:
    """Render the Lean program that audits *modules* against the assumption contract.

    The strict audit's rules hold with one exception: a theorem that an open
    article names may keep ``sorry`` in its proof. Whatever reaches such a
    statement is reported as conditional on it, and must belong to an article
    whose Markdown dependencies reach it. *replay* is as for
    :func:`render_probe`.
    """

    if not modules:
        raise AuditInputError("refusing to render an empty open-statement audit")
    target_modules = _json_modules(modules)
    # One string literal, not a Lean term: a term with thousands of entries
    # exceeds the elaborator's and code generator's recursion limits.
    table = json.dumps(
        [
            [
                _json_declaration_name(entry.name),
                entry.article,
                entry.is_open,
                [_json_declaration_name(name) for name in entry.allowed],
                entry.state,
                entry.state in _WANTED_STATES,
            ]
            for entry in declarations
        ],
        ensure_ascii=False,
        separators=(",", ":"),
    )
    articles = json.dumps(table, ensure_ascii=False)
    return f"{_PROBE}\nrun_cmd autoformAuditOpen {target_modules} {articles} {_json_replay(replay)}\n"


def replay_input(
    modules: tuple[str, ...], unpack: Path, search_path: str, record: Path | None, toolchain: str
) -> dict[str, object]:
    """What the probe needs to skip the kernel replay of modules a record covers.

    Each root module's digest covers its ``.olean`` files as unpacked under
    *unpack*. The dependency digest covers this helper, which carries the probe,
    *toolchain*, the ``lean-toolchain`` text, and every ``.olean`` and ``.ir``
    file on *search_path* outside *unpack*, which is what the probe loads
    besides the root package. *record* is the record of the last full replay on main, which
    only a pull request reads; one this helper cannot read means a full replay.
    """

    digests: list[object] = []
    for module in modules:
        parts = _module_parts(module, module)
        digests.append([list(parts), _module_digest(unpack.joinpath(*parts[:-1], parts[-1]))])
    loaded = None
    if record is not None:
        try:
            loaded = _load_record(record)
        except AuditInputError as exc:
            print(f"warning: {exc}; every root module is replayed", file=sys.stderr)
    return {
        "dependencies": _dependency_digest(unpack, search_path, toolchain),
        "digests": digests,
        "record": loaded,
    }


def _module_digest(stem: Path) -> str:
    """The SHA-256 of a module's ``.olean``, ``.olean.server`` and ``.olean.private``, each named."""

    digest = hashlib.sha256()
    for suffix in _OLEAN_PARTS:
        path = stem.with_name(f"{stem.name}{suffix}")
        if path.is_file():
            digest.update(f"{suffix} {path.stat().st_size}\0".encode())
            _hash_file(digest, path)
        else:
            digest.update(f"{suffix} absent\0".encode())
    return digest.hexdigest()


def _dependency_digest(unpack: Path, search_path: str, toolchain: str) -> str:
    """The SHA-256 of this helper, *toolchain* and every ``.olean`` and ``.ir`` file on *search_path* outside *unpack*.

    Each file counts with its entry's place on the path and its path inside that
    entry, so the digest does not depend on where the runner checks out the
    repository. A symbolic link inside an entry makes the digest one no record
    holds, since Lean would load what it points to.
    """

    digest = hashlib.sha256()
    digest.update(b"autoform replay dependencies 1\0")
    _hash_file(digest, Path(__file__))
    digest.update(f"\0toolchain {toolchain.strip()}\0".encode())
    skipped = os.path.realpath(unpack)
    for index, entry in enumerate(search_path.split(os.pathsep)):
        if not entry or os.path.realpath(entry) == skipped or not os.path.isdir(entry):
            continue
        digest.update(f"entry {index}\0".encode())
        for directory, subdirectories, files in os.walk(entry):
            subdirectories.sort()
            if any(os.path.islink(os.path.join(directory, name)) for name in (*subdirectories, *files)):
                digest.update(os.urandom(32))
            for name in sorted(files):
                path = Path(directory, name)
                if name.endswith((*_OLEAN_PARTS, ".ir")) and path.is_file() and not path.is_symlink():
                    relative = path.relative_to(entry).as_posix()
                    digest.update(f"{relative} {path.stat().st_size}\0".encode())
                    _hash_file(digest, path)
    return digest.hexdigest()


def _hash_file(digest: "hashlib._Hash", path: Path) -> None:
    with path.open("rb") as stream:
        while chunk := stream.read(1 << 20):
            digest.update(chunk)


def _load_record(path: Path) -> dict[str, object]:
    """Read a replay record that main's audit job wrote, checking only its outline; the probe reads the rest."""

    try:
        size = path.stat().st_size
        if size > _MAX_RECORD_BYTES:
            raise AuditInputError(f"replay record is larger than {_MAX_RECORD_BYTES} bytes: {path}")
        record = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise AuditInputError(f"cannot read replay record {path}: {exc}") from exc
    if (
        not isinstance(record, dict)
        or record.get("format") != _RECORD_FORMAT
        or not isinstance(record.get("dependencies"), str)
        or not isinstance(record.get("modules"), list)
    ):
        raise AuditInputError(f"replay record is not in format {_RECORD_FORMAT}: {path}")
    return record


def _json_replay(replay: dict[str, object] | None) -> str:
    """Spell the replay input as one Lean string of JSON, as the module list is."""

    if replay is None:
        replay = {"dependencies": "", "digests": [], "record": None}
    return json.dumps(json.dumps(replay, ensure_ascii=False, separators=(",", ":")), ensure_ascii=False)


def _json_modules(modules: tuple[str, ...]) -> str:
    """Spell *modules* as one Lean string of JSON name components.

    A list literal of names would be compiled, and Lean's code generator gives
    up on one of more than about 1,500 entries.
    """

    # Lean reads a JSON surrogate pair as two NUL characters, so characters
    # outside the Basic Multilingual Plane must stay as they are.
    table = json.dumps(
        [list(_module_parts(module, module)) for module in modules], ensure_ascii=False, separators=(",", ":")
    )
    return json.dumps(table, ensure_ascii=False)


def _json_declaration_name(name: str) -> list[str | int]:
    """Spell a declaration name as its components, as the skeleton probe does."""

    return [
        int(part) if not quoted and part.isascii() and part.isdigit() else part
        for part, quoted in _declaration_name_parts(name, name)
    ]


def main(argv: list[str] | None = None) -> int:
    arguments = sys.argv[1:] if argv is None else argv
    reads = {
        "--root-package": root_package_from_config,
        "--policy": blueprint_policy,
        "--remove-lake-state": _remove_lake_state_listed_on_stdin,
        "--remove-root-sources": _remove_root_sources_listed_on_stdin,
    }
    if arguments == ["--refuse-symlinks"]:
        try:
            print(_refuse_symlinks_listed_on_stdin())
        except AuditInputError as exc:
            print(f"error: {exc}", file=sys.stderr)
            return 1
        return 0
    if len(arguments) == 2 and arguments[0] in reads:
        try:
            print(reads[arguments[0]](Path(arguments[1])))
        except AuditInputError as exc:
            print(f"error: {exc}", file=sys.stderr)
            return 1
        return 0
    if len(arguments) == 4 and arguments[0] == "--dependencies":
        try:
            print(" ".join(dependency_targets(Path(arguments[2]), arguments[1], Path(arguments[3]))))
        except (AuditInputError, OSError) as exc:
            print(f"error: {exc}", file=sys.stderr)
            return 1
        return 0
    if (len(arguments) == 3 and arguments[0] == "--restore-build") or (
        len(arguments) == 2 and arguments[0] == "--prune-build"
    ):
        try:
            if arguments[0] == "--restore-build":
                count = restore_build(Path(arguments[1]), Path(arguments[2]))
                print(f"restored {count} file(s) of main's build")
            else:
                removed = prune_build(Path(arguments[1]))
                for path in removed:
                    print(f"removed {path}, which this build does not have")
        except (AuditInputError, OSError) as exc:
            print(f"error: {exc}", file=sys.stderr)
            return 1
        return 0
    unpack: Path | None = None
    if len(arguments) > 2 and arguments[0] == "--unpack":
        unpack = Path(arguments[1])
        arguments = arguments[2:]
    replay_arguments: tuple[str, str] | None = None
    if unpack is not None and len(arguments) > 3 and arguments[0] == "--replay":
        replay_arguments = (arguments[1], arguments[2])
        arguments = arguments[3:]
    contract: Path | None = None
    form: str | None = None
    if len(arguments) == 5 and arguments[0] in {"--open-statements", "--targets"}:
        form = arguments[0]
        contract = Path(arguments[1])
        arguments = arguments[2:]
    flags = {
        "--root-package",
        "--policy",
        "--refuse-symlinks",
        "--remove-lake-state",
        "--remove-root-sources",
        "--dependencies",
        "--restore-build",
        "--prune-build",
        "--unpack",
        "--replay",
        "--open-statements",
        "--targets",
    }
    if len(arguments) != 3 or arguments[0] in flags:
        print(
            "usage: autoform_audit.py --root-package EVALUATED_CONFIG\n"
            "   or: autoform_audit.py --policy BLUEPRINT_DIR\n"
            "   or: autoform_audit.py --refuse-symlinks < NUL_SEPARATED_LS_FILES_STAGE\n"
            "   or: autoform_audit.py --remove-lake-state LAKE_MANIFEST < NUL_SEPARATED_PATHS\n"
            "   or: autoform_audit.py --remove-root-sources EVALUATED_CONFIG < NUL_SEPARATED_PATHS\n"
            "   or: autoform_audit.py --dependencies ROOT_PACKAGE ROOT_BUILD_ARCHIVE LEAN_LIBDIR\n"
            "   or: autoform_audit.py --restore-build MAIN_BUILD_ARCHIVE BUILD_DIR\n"
            "   or: autoform_audit.py --prune-build BUILD_DIR\n"
            "   or: autoform_audit.py [--unpack DIR [--replay SEARCH_PATH RECORD]] ROOT_PACKAGE ROOT_BUILD_ARCHIVE "
            "OUTPUT_PROBE\n"
            "   or: autoform_audit.py [--unpack DIR [--replay SEARCH_PATH RECORD]] --targets CONTRACT ROOT_PACKAGE "
            "ROOT_BUILD_ARCHIVE OUTPUT_PROBE\n"
            "   or: autoform_audit.py [--unpack DIR [--replay SEARCH_PATH RECORD]] --open-statements CONTRACT "
            "ROOT_PACKAGE ROOT_BUILD_ARCHIVE OUTPUT_PROBE",
            file=sys.stderr,
        )
        return 2
    root_package = arguments[0]
    archive, output = map(Path, arguments[1:])
    declarations: tuple[ArticleDeclaration, ...] = ()
    replay: dict[str, object] | None = None
    try:
        modules = modules_from_archive(archive, root_package, unpack)
        if replay_arguments is not None and unpack is not None:
            search_path, record = replay_arguments
            toolchain = Path("lean-toolchain")
            replay = replay_input(
                modules,
                unpack,
                search_path,
                Path(record) if record else None,
                toolchain.read_text(encoding="utf-8") if toolchain.is_file() else "",
            )
        if form == "--open-statements":
            declarations = load_assumption_contract(contract)
            probe = render_open_probe(modules, declarations, replay)
        else:
            if form == "--targets":
                declarations = load_target_contract(contract)
            probe = render_probe(modules, declarations, replay)
        output.write_text(probe, encoding="utf-8")
    except (AuditInputError, OSError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1
    if form is None:
        print(f"prepared kernel-trust audit for {len(modules)} root-package module(s)")
    elif form == "--targets":
        targets = len({entry.name for entry in declarations})
        print(
            f"prepared kernel-trust audit for {len(modules)} root-package module(s) "
            f"and {targets} lean: target(s)"
        )
    else:
        candidates = len({entry.name for entry in declarations if entry.is_open})
        print(
            f"prepared open-statement audit for {len(modules)} root-package module(s) "
            f"and {candidates} open statement candidate(s)"
        )
    if replay is not None and replay["record"] is not None:
        print("read main's record of its last full kernel replay")
    return 0


# The probe's Lean, a verbatim copy of autoform-bot's autoform_cli/probes/audit_probe.lean,
# which is where to edit it; scripts/sync_audit_probe.py writes this copy.
_PROBE = r"""import Lean.Elab.Command
import Lean.Compiler.ImplementedByAttr
import Lean.Data.Json
import Lean.Replay

open Lean Elab Command

-- The kernel-trust probe that `.github/autoform_audit.py` writes. Its source is
-- autoform-bot's autoform_cli/probes/audit_probe.lean: the helper carries a
-- verbatim copy and appends one `run_cmd` line, which passes the build's modules,
-- the contract's table and the replay input to `autoformAuditStrict` or
-- `autoformAuditOpen`.
--
-- The header is the toolchain's Lean alone. The build is imported at run time,
-- into an environment of its own, so none of its declarations, instances,
-- macros, elaborators or initializers apply to this file.

/-- A name spelled as its components: strings, and numbers for numeric ones. -/
def autoformAuditNameOf (json : Json) : Except String Name := do
  let mut name := Name.anonymous
  for part in (← json.getArr?) do
    match part with
    | .str text => name := Name.str name text
    | _ => name := Name.num name (← part.getNat?)
  return name

/-- The root package's modules, each spelled as its components. -/
def autoformAuditReadModules (text : String) : Except String (List Name) := do
  (← (← _root_.Lean.Json.parse text).getArr?).toList.mapM autoformAuditNameOf

/-- Per `lean:` target: its name, its article, the article's state, and whether
a wanted placeholder may back that state. -/
def autoformAuditReadTargets (text : String) : Except String (Array (Name × String × String × Bool)) := do
  (← (← _root_.Lean.Json.parse text).getArr?).mapM fun entry => do
    let declName ← autoformAuditNameOf (← entry.getArrVal? 0)
    let article ← (← entry.getArrVal? 1).getStr?
    let state ← (← entry.getArrVal? 2).getStr?
    let mayBeWanted ← (← entry.getArrVal? 3).getBool?
    return (declName, article, state, mayBeWanted)

/-- Per article declaration: its name, its article, whether the article is an
open statement, the open statements the declaration may rest on, the article's
state, and whether a wanted placeholder may back that state. -/
def autoformOpenAuditReadArticles (text : String) :
    Except String (Array (Name × String × Bool × Array Name × String × Bool)) := do
  (← (← _root_.Lean.Json.parse text).getArr?).mapM fun entry => do
    let declName ← autoformAuditNameOf (← entry.getArrVal? 0)
    let article ← (← entry.getArrVal? 1).getStr?
    let isOpen ← (← entry.getArrVal? 2).getBool?
    let allowedOpen ← (← (← entry.getArrVal? 3).getArr?).mapM autoformAuditNameOf
    let state ← (← entry.getArrVal? 4).getStr?
    let mayBeWanted ← (← entry.getArrVal? 5).getBool?
    return (declName, article, isOpen, allowedOpen, state, mayBeWanted)

/-- The wrapper at the end of a Batteries wanted placeholder's type. Batteries
elaborates `theorem_wanted` and `proof_wanted` to a private `def` of type
`ProofWanted T`, `def_wanted` and `instance_wanted` to one of type `DefWanted T`,
and a `def_wanted` with a body to one of type `DerivedWanted T`. -/
partial def autoformAuditWantedHead : Expr → Option Name
  | .forallE _ _ body _ => autoformAuditWantedHead body
  | .mdata _ e => autoformAuditWantedHead e
  | e => match e.getAppFn.constName? with
    | some head => if head == `ProofWanted || head == `DefWanted || head == `DerivedWanted then some head else none
    | none => none

/-- The root package's wanted placeholders by the name an article writes, which
`env.find?` misses because Batteries declares each one `private`. -/
def autoformAuditWantedIndex (env : Environment) (isRoot : Name → Bool) : Std.HashMap Name (Array Name) := Id.run do
  let mut index : Std.HashMap Name (Array Name) := {}
  for (declName, info) in env.constants do
    if isRoot declName && isPrivateName declName && (autoformAuditWantedHead info.type).isSome then
      let user := privateToUserName declName
      index := index.insert user ((index.getD user #[]).push declName)
  return index

/-- What a target names: the declaration of that name, else the one root-package
wanted placeholder of that name. The error is how many placeholders share the
name: none, or several, which select none, as the lexical index does. -/
def autoformAuditResolve (env : Environment) (wanted : Std.HashMap Name (Array Name)) (declName : Name) :
    Except Nat (Name × ConstantInfo) :=
  match env.find? declName with
  | some info => .ok (declName, info)
  | none => match (wanted.getD declName #[]).toList with
    | [placeholder] => match env.find? placeholder with
      | some info => .ok (placeholder, info)
      | none => .error 0
    | found => .error found.length

/-- The types and constructors of one mutual inductive block refer to each
other. Nothing else in one module's view of a safe environment does, so the walk
treats a block as one node. Copies Lean merged can still close a cycle, which
`autoformAuditCycleMark` fails closed on. -/
def autoformAuditBlockOf (env : Environment) (declName : Name) : Name :=
  let induct := match env.find? declName with
    | some (.ctorInfo info) => info.induct
    | _ => declName
  match env.find? induct with
  | some (.inductInfo info) => info.all.head?.getD induct
  | _ => declName

/-- Every copy of each name that more than one imported module declares. Lean
keeps one, a theorem over an axiom and the later of two theorems, but a module
that imports only another copy rests on that one, so the walk reads them all. -/
def autoformAuditSharedCopies (env : Environment) : Std.HashMap Name (Array ConstantInfo) := Id.run do
  let data := env.header.moduleData
  -- Lean adds each name to the imported constants once, so the counts agree unless one repeats.
  if data.foldl (fun total module => total + module.constNames.size) 0 == env.constants.map₁.size then
    return {}
  let mut copies : Std.HashMap Name (Array ConstantInfo) := {}
  let mut moduleIdx := 0
  for module in data do
    for declName in module.constNames, info in module.constants do
      if let some first := env.getModuleIdxFor? declName then
        if first.toNat != moduleIdx then
          let earlier := copies.getD declName <| Option.toArray <| do
            let held ← data[first.toNat]?
            held.constants[(← held.constNames.idxOf? declName)]?
          copies := copies.insert declName (earlier.push info)
    moduleIdx := moduleIdx + 1
  return copies

/-- The root of the marks `autoformAuditCycleMark` makes. -/
def autoformAuditCycleRoot : Name := .mkSimple "autoform audit cycle"

/-- The walk's entry for `node` while it is in progress. Within one module's view
the walk meets no unfinished node but the one it is at, since a block is one node.
Every copy is read at once, though, so copies from different modules can close a
cycle no module has, and a node finished against an unfinished one could miss
axioms. A node that reads the mark keeps it, so it fails the audit, and the
cache lists the cycle's nodes under the mark for the error. -/
def autoformAuditCycleMark (node : Name) : Name := autoformAuditCycleRoot ++ node

/-- The modules that declare `declName`, in the order they load. -/
def autoformAuditDeclaringModules (env : Environment) (declName : Name) : Array Name := Id.run do
  let mut found : Array Name := #[]
  for moduleName in env.header.moduleNames, data in env.header.moduleData do
    if data.constNames.contains declName then
      found := found.push moduleName
  return found

/-- The error for a declaration whose axioms hold the cycle mark `mark`: each
name of the cycle that several modules declare, with those modules. -/
def autoformAuditCycleError (env : Environment) (copies : Std.HashMap Name (Array ConstantInfo))
    (cache : Std.HashMap Name (Array Name)) (subject : MessageData) (mark : Name) : MessageData :=
  let cycle := cache.getD mark #[]
  let shared := cycle.filter copies.contains
  let named := (if shared.isEmpty then cycle else shared).toList.map fun member =>
    m!"{member} in {MessageData.joinSep ((autoformAuditDeclaringModules env member).toList.map MessageData.ofName) " and "}"
  m!"{subject} rests on a cycle that only merged copies form, which no module has: {MessageData.joinSep named ", "}; rename one of those copies so the audit can run"

/-- The copies of `declName` the walk reads: those `autoformAuditSharedCopies`
lists, or the one Lean keeps. -/
def autoformAuditCopiesOf (env : Environment) (copies : Std.HashMap Name (Array ConstantInfo)) (declName : Name) :
    Array ConstantInfo :=
  match copies.get? declName with
  | some found => found
  | none => (env.find? declName).toArray

/-- The constants a node refers to in every copy of its name, as `collectAxioms`
follows them, except that an open statement's proof is not entered: a dependent
rests on the statement, whatever its proof uses. -/
def autoformAuditEdges (env : Environment) (copies : Std.HashMap Name (Array ConstantInfo))
    (openSet : Std.HashSet Name) (node : Name) : Array Name :=
  (autoformAuditCopiesOf env copies node).foldl (init := (#[] : Array Name)) fun used info => used ++ match info with
    | .inductInfo info =>
      info.all.foldl (init := (#[] : Array Name)) fun used induct =>
        match env.find? induct with
        | some (.inductInfo block) =>
          block.ctors.foldl (init := used ++ block.type.getUsedConstants) fun used ctor =>
            used ++ ((env.find? ctor).map (·.type.getUsedConstants)).getD #[]
        | _ => used
    | .thmInfo info =>
      if openSet.contains node then info.type.getUsedConstants
      else info.type.getUsedConstants ++ info.value.getUsedConstants
    | .defnInfo info => info.type.getUsedConstants ++ info.value.getUsedConstants
    | .opaqueInfo info => info.type.getUsedConstants ++ info.value.getUsedConstants
    | info => info.type.getUsedConstants

/-- The axioms a node depends on, sorted as `collectAxioms` sorts them. The
walk reads types and values itself instead of the axiom tables the oleans
store, keeps an explicit stack because dependency chains are deep and this
runs in the interpreter, and shares its cache across calls. A name with an
axiom among its copies counts as an axiom, and so does a name that no module
declares, so every check fails closed on it, as on a cycle mark. -/
def autoformAuditAxioms (env : Environment) (copies : Std.HashMap Name (Array ConstantInfo)) (declName : Name) :
    StateM (Std.HashMap Name (Array Name)) (Array Name) := do
  let start := autoformAuditBlockOf env declName
  if let some known := (← get).get? start then
    return known
  modify (·.insert start #[autoformAuditCycleMark start])
  let mut stack : Array (Name × Array Name × Nat) := #[(start, autoformAuditEdges env copies {} start, 0)]
  let mut unfinished : Std.HashSet Name := ({} : Std.HashSet Name).insert start
  while !stack.isEmpty do
    let (node, edges, next) := stack.back!
    if h : next < edges.size then
      stack := stack.set! (stack.size - 1) (node, edges, next + 1)
      let target := autoformAuditBlockOf env edges[next]
      unless (← get).contains target do
        modify (·.insert target #[autoformAuditCycleMark target])
        unfinished := unfinished.insert target
        stack := stack.push (target, autoformAuditEdges env copies {} target, 0)
    else
      let infos := autoformAuditCopiesOf env copies node
      let mut axioms : Array Name :=
        if infos.isEmpty || infos.any (· matches .axiomInfo _) then #[node] else #[]
      for used in edges do
        let target := autoformAuditBlockOf env used
        if target == node then
          continue
        if unfinished.contains target then
          -- The nodes from `target` up to this one close the cycle.
          let cycle := (stack.toList.map (·.1)).dropWhile (· != target)
          modify fun cache => cache.insert (autoformAuditCycleMark target)
            (cycle.foldl (fun known member => if known.contains member then known else known.push member)
              (cache.getD (autoformAuditCycleMark target) #[]))
        for found in ((← get).get? target).getD #[] do
          unless axioms.contains found do
            axioms := axioms.push found
      modify (·.insert node (axioms.qsort Name.lt))
      unfinished := unfinished.erase node
      stack := stack.pop
  return ((← get).get? start).getD #[]

/-- For every computable recursive definition, `partial def` included, Lean adds
a partial copy `X._unsafe_rec` for the compiler to run. No safe declaration can
refer to one, and the kernel replay skips them, so the root scan skips them too.
A `lean:` target that names one is still refused. -/
def autoformAuditCompiledCopy (declName : Name) (info : ConstantInfo) : Bool :=
  info.isPartial && (Compiler.isUnsafeRecName? declName).isSome

/-- From Lean v4.36, every inductive type `T` that eliminates into `Type` gets an
unsafe `T.ctorIdx._impl`, which a safe `T.ctorIdx` names as its
`implemented_by`. Like `_unsafe_rec`, it exists for the compiler, and no safe
declaration can refer to one, so the root scan skips it. Only that pairing
counts: a constant with the name alone is refused as unsafe, and a `lean:`
target that names a real one is refused as well. -/
def autoformAuditCtorIdxImpl (env : Environment) (declName : Name) (info : ConstantInfo) : Bool :=
  match declName with
  | .str (.str typeName "ctorIdx") "_impl" =>
    let ctorIdx := Name.str typeName "ctorIdx"
    info.isUnsafe && Compiler.getImplementedBy? env ctorIdx == some declName &&
      (env.find? typeName).any (· matches .inductInfo _) &&
      (env.find? ctorIdx).any fun ctorIdxInfo => !ctorIdxInfo.isUnsafe && !ctorIdxInfo.isPartial
  | _ => false

/-- Whether a declaration is unsafe or partial, as the skeleton probe reads
safety: a `partial def` is a safe `opaque` whose compiled copy is partial, so
the audit refuses it under its own name. -/
def autoformAuditUnsafeOrPartial (env : Environment) (declName : Name) (info : ConstantInfo) : Bool :=
  info.isUnsafe || info.isPartial ||
    ((info matches .opaqueInfo _) && (env.find? (Compiler.mkUnsafeRecName declName)).any (·.isPartial))

/-- The open statements a node rests on. A constant outside the root package
contributes none: the audit requires those to be free of `sorry`. -/
partial def autoformOpenAuditOpenHits (env : Environment) (copies : Std.HashMap Name (Array ConstantInfo))
    (isRoot : Name → Bool) (openSet : Std.HashSet Name) (node : Name) :
    StateM (Std.HashMap Name (Array Name)) (Array Name) := do
  if let some known := (← get).get? node then
    return known
  -- In progress. Only recursion through unsafe or partial constants comes back here, and every root that
  -- reaches it fails the safety check or the kernel replay.
  modify (·.insert node #[])
  let mut hits : Array Name := if openSet.contains node then #[node] else #[]
  for used in autoformAuditEdges env copies openSet node do
    if used == ``sorryAx || !isRoot used then
      continue
    let target := autoformAuditBlockOf env used
    if target == node then
      continue
    for hit in (← autoformOpenAuditOpenHits env copies isRoot openSet target) do
      unless hits.contains hit do
        hits := hits.push hit
  hits := hits.qsort Name.lt
  modify (·.insert node hits)
  return hits

/-- Whether a node rests on a root declaration that failed the audit, through the
same edges as `autoformOpenAuditOpenHits`: a declaration whose `where` clause or
other auxiliary failed gets no status line. -/
partial def autoformOpenAuditReachesFailed (env : Environment) (copies : Std.HashMap Name (Array ConstantInfo))
    (isRoot : Name → Bool) (openSet : Std.HashSet Name) (failed : Std.HashSet Name) (node : Name) :
    StateM (Std.HashMap Name Bool) Bool := do
  if let some known := (← get).get? node then
    return known
  modify (·.insert node false)
  let mut broken := failed.contains node
  for used in autoformAuditEdges env copies openSet node do
    if broken then
      break
    if used == ``sorryAx || !isRoot used then
      continue
    let target := autoformAuditBlockOf env used
    if target == node then
      continue
    broken := failed.contains used || (← autoformOpenAuditReachesFailed env copies isRoot openSet failed target)
  modify (·.insert node broken)
  return broken

def autoformOpenAuditNameList (names : Array Name) : MessageData :=
  MessageData.joinSep (names.toList.map MessageData.ofName) ", "

/-- The declarations of the build that belong to the root package: those whose
first declaring module, in import order, is one of its modules, read from each
module's own list of the constants it declares. -/
def autoformAuditRootNames (env : Environment) (targetModules : List Name) : Std.HashSet Name := Id.run do
  let moduleNames := env.header.moduleNames
  let mut seen : Std.HashSet Name := {}
  let mut roots : Std.HashSet Name := {}
  let mut moduleIdx := 0
  for data in env.header.moduleData do
    let isTarget := targetModules.contains moduleNames[moduleIdx]!
    moduleIdx := moduleIdx + 1
    for declName in data.constNames do
      unless seen.contains declName do
        seen := seen.insert declName
        if isTarget then
          roots := roots.insert declName
  return roots

/-- Whether `moduleName` names one file below a search-path entry: it has a
component, and each is a non-empty string that is neither `.` nor `..` and
holds no path separator, no colon and no ASCII control character. -/
def autoformAuditPlainModuleName (moduleName : Name) : Bool :=
  !moduleName.isAnonymous && moduleName.components.all fun part =>
    match part with
    | .str .anonymous text =>
      !text.isEmpty && text != "." && text != ".." &&
        !text.any fun c => c.val < 0x20 || c.val == 0x7f || c == ':' || System.FilePath.pathSeparators.contains c
    | _ => false

/-- Whether Lean loads the modules whose first component is `root` from one of
`rootBuilds`: it looks them up in the first entry of `searchPath` that holds
that component. -/
def autoformAuditLoadsFromRootBuild (searchPath : List System.FilePath)
    (rootBuilds : Array System.FilePath) (root : String) : IO Bool := do
  for entry in searchPath do
    if (← (entry / root).isDir) || (← (entry / (root ++ ".olean")).pathExists) then
      return rootBuilds.contains (← IO.FS.realPath entry)
  return false

/-- The build: the root package's modules and what they import, loaded from the
search path in `AUTOFORM_AUDIT_LEAN_PATH` once nothing on it can stand in for the
toolchain's library or for a root module, once every module loaded from the root
package's build is a root module whose constant names match its constants, and
once no theorem of the build stands in for an axiom. -/
def autoformAuditImportBuild (targetModules : List Name) : CommandElabM Environment := do
  -- `lake env` puts the project's libraries ahead of the toolchain's, so a
  -- root module under `Lean` or `Init` could have replaced this header.
  if (← IO.getEnv "LEAN_PATH").isSome then
    throwError "LEAN_PATH is set, so this probe's imports may come from the project; run it with plain lean, not lake env: AUTOFORM_AUDIT_LEAN_PATH=\"$(lake env printenv LEAN_PATH)\" LEAN_ABORT_ON_PANIC=1 lean PROBE"
  let some projectPath ← IO.getEnv "AUTOFORM_AUDIT_LEAN_PATH"
    | throwError "AUTOFORM_AUDIT_LEAN_PATH is not set; run the probe as AUTOFORM_AUDIT_LEAN_PATH=\"$(lake env printenv LEAN_PATH)\" LEAN_ABORT_ON_PANIC=1 lean PROBE"
  -- The toolchain's library comes first, so `propext` and every other core
  -- name mean the toolchain's constants. A root module under one of its
  -- entries would be looked up there instead: it would fail to load, or the
  -- toolchain's module of the same name would load and go unaudited.
  let libDir ← getLibDir (← getBuildDir)
  let projectEntries := System.SearchPath.parse projectPath
  let mut seenRoots : Array String := #[]
  let mut rootBuilds : Array System.FilePath := #[]
  for moduleName in targetModules do
    let root := moduleName.getRoot.toString (escape := false)
    if (← (libDir / root).isDir) || (← (libDir / (root ++ ".olean")).pathExists) then
      throwError "root module {moduleName} shares its first component {root} with the toolchain's library; rename the module so the audit can run"
    if seenRoots.contains root then
      continue
    seenRoots := seenRoots.push root
    -- Lean loads a module from the first entry that holds its first component,
    -- and Lake lists dependency libraries first, so a dependency that ships a
    -- file under the same component would stand in for the root package's.
    let mut holders : Array System.FilePath := #[]
    for entry in projectEntries do
      if (← (entry / root).isDir) || (← (entry / (root ++ ".olean")).pathExists) then
        let real ← IO.FS.realPath entry
        unless holders.contains real do
          holders := holders.push real
    if holders.size > 1 then
      let listed := ", ".intercalate (holders.toList.map (·.toString))
      throwError "root module {moduleName} shares its first component {root} with another library on the search path ({listed}); rename the module so the audit can run"
    for holder in holders do
      unless rootBuilds.contains holder do
        rootBuilds := rootBuilds.push holder
  searchPathRef.set (libDir :: projectEntries)
  -- Without extensions no `initialize` block of the build runs. `Init` comes
  -- along even when the build never imports it, so a build that declares a
  -- core name of its own, such as `propext`, clashes with the toolchain's on
  -- import, is merged with it when it is an identical theorem or Prop-valued
  -- axiom, or is refused below, instead of passing the allowlist by name.
  let env ← importModules (#[({ module := `Init } : Import)] ++ targetModules.toArray.map ({ module := · }))
    {} (loadExts := false)
  -- Every loaded module must have a plain name, every module loaded from the
  -- root package's build, found as Lean's own lookup finds it, must be one the
  -- audit was given, and each root module's list of constant names must name
  -- its constants.
  let targets : Std.HashSet Name := targetModules.foldl (·.insert ·) {}
  let mut fromRootBuild : Std.HashMap String Bool := {}
  for moduleName in env.header.moduleNames, data in env.header.moduleData do
    unless autoformAuditPlainModuleName moduleName do
      throwError "the build imports {moduleName}, which is not a plain module name; rebuild from a clean checkout so the audit can run"
    let root := moduleName.getRoot.toString (escape := false)
    let loaded ← match fromRootBuild.get? root with
      | some known => pure known
      | none => autoformAuditLoadsFromRootBuild (libDir :: projectEntries) rootBuilds root
    fromRootBuild := fromRootBuild.insert root loaded
    if loaded && !targets.contains moduleName then
      throwError "{moduleName} loads from the root package's build, but the audit was not given that module; rebuild from a clean checkout so the audit can run"
    if targets.contains moduleName && data.constNames != data.constants.map (·.name) then
      throwError "the constant names of root module {moduleName} do not match its constants; rebuild from a clean checkout so the audit can run"
  -- Lean keeps one of two same-named theorems, for the equation lemmas several
  -- modules generate, and lets a theorem stand in for an axiom of the same
  -- type, for the theorems the module system exports as axioms. A theorem
  -- restating an axiom such as `Lean.trustCompiler`, whose type is `True`,
  -- would take it out of the audit.
  let moduleNames := env.header.moduleNames
  let mut replaced : Std.HashMap Name Name := {}
  let mut moduleIdx := 0
  for data in env.header.moduleData do
    for declName in data.constNames, info in data.constants do
      if info matches .axiomInfo _ then
        if let some (.thmInfo _) := env.find? declName then
          replaced := replaced.insert declName moduleNames[moduleIdx]!
    moduleIdx := moduleIdx + 1
  unless replaced.isEmpty do
    moduleIdx := 0
    for data in env.header.moduleData do
      for declName in data.constNames, info in data.constants do
        if let some axiomModule := replaced.get? declName then
          if info matches .thmInfo _ then
            throwError "{moduleNames[moduleIdx]!} declares a theorem {declName} in place of the axiom {axiomModule} declares; rename one of them so the audit can run"
      moduleIdx := moduleIdx + 1
    throwError "a theorem of the build stands in for an axiom; rename it so the audit can run"
  return env

/-- The axioms a declaration of the build depends on, through `cache`, which
every call of one audit shares. -/
def autoformAuditAxiomsOf (env : Environment) (copies : Std.HashMap Name (Array ConstantInfo))
    (cache : IO.Ref (Std.HashMap Name (Array Name))) (declName : Name) : IO (Array Name) := do
  let (found, updated) := Id.run ((autoformAuditAxioms env copies declName).run (← cache.get))
  cache.set updated
  return found

/-- What a replay record holds for one root module: the digest of its `.olean`
files, the root modules its `.olean` imports, the other root modules that declare
a name its declarations refer to, and, for each such name that more than one
module declares, the module whose copy the build keeps. -/
structure AutoformAuditReplayEntry where
  digest : String
  imports : Array Name
  uses : Array Name
  pins : Array (Name × Name)
  deriving BEq

/-- What the helper passes for the kernel replay: a digest of everything outside
the root package that the build loads, each root module's digest, and, on a pull
request, the record of the last full replay on main. -/
structure AutoformAuditReplayInput where
  dependencies : String
  digests : Std.HashMap Name String
  record : Option (String × Std.HashMap Name AutoformAuditReplayEntry)
  /-- Why a record the helper passed could not be read; the replay is then full. -/
  unreadable : Option String := none

def autoformAuditReadReplayEntry (json : Json) : Except String AutoformAuditReplayEntry := do
  let digest ← (← json.getObjVal? "digest").getStr?
  let imports ← (← (← json.getObjVal? "imports").getArr?).mapM autoformAuditNameOf
  let uses ← (← (← json.getObjVal? "uses").getArr?).mapM autoformAuditNameOf
  let pins ← (← (← json.getObjVal? "pins").getArr?).mapM fun pin => do
    return (← autoformAuditNameOf (← pin.getArrVal? 0), ← autoformAuditNameOf (← pin.getArrVal? 1))
  return { digest, imports, uses, pins }

/-- The replay input, as the helper writes it. -/
def autoformAuditReadReplay (text : String) : Except String AutoformAuditReplayInput := do
  let json ← _root_.Lean.Json.parse text
  let dependencies ← (← json.getObjVal? "dependencies").getStr?
  let mut digests : Std.HashMap Name String := {}
  for entry in (← (← json.getObjVal? "digests").getArr?) do
    digests := digests.insert (← autoformAuditNameOf (← entry.getArrVal? 0)) (← (← entry.getArrVal? 1).getStr?)
  let recordJson ← json.getObjVal? "record"
  if recordJson matches .null then
    return { dependencies, digests, record := none }
  let record : Except String (String × Std.HashMap Name AutoformAuditReplayEntry) := do
    let mut modules : Std.HashMap Name AutoformAuditReplayEntry := {}
    for entry in (← (← recordJson.getObjVal? "modules").getArr?) do
      modules := modules.insert (← autoformAuditNameOf (← entry.getArrVal? 0))
        (← autoformAuditReadReplayEntry (← entry.getArrVal? 1))
    return ((← (← recordJson.getObjVal? "dependencies").getStr?), modules)
  match record with
  | .ok record => return { dependencies, digests, record := some record }
  | .error message => return { dependencies, digests, record := none, unreadable := some message }

/-- A name as the helper spells it: its components, strings and numbers. -/
def autoformAuditNameJson (name : Name) : Json :=
  Json.arr <| name.components.toArray.map fun part =>
    match part with
    | .num _ n => toJson n
    | _ => toJson (part.getString!)

/-- Names in one fixed order, so a record lists each set the same way every run. -/
def autoformAuditSortNames (names : Std.HashSet Name) : Array Name :=
  names.toArray.insertionSort fun a b => Name.cmp a b == .lt

/-- The module whose copy of each shared name the build keeps: the last module
that declares it, since Lean keeps the later of two theorems stated the same way
(and the build refuses a theorem in place of an axiom before this runs). -/
def autoformAuditKeptCopies (env : Environment) (copies : Std.HashMap Name (Array ConstantInfo)) :
    Std.HashMap Name Name := Id.run do
  let moduleNames := env.header.moduleNames
  let mut kept : Std.HashMap Name Name := {}
  let mut moduleIdx := 0
  for data in env.header.moduleData do
    for declName in data.constNames do
      if copies.contains declName then
        kept := kept.insert declName moduleNames[moduleIdx]!
    moduleIdx := moduleIdx + 1
  return kept

/-- The root modules that declare each name, read from each module's own list of
the constants it declares. Lean's map from a name to its module also holds names
a module declares only for the compiler, so it does not answer this. -/
def autoformAuditRootDeclarers (env : Environment) (targetModules : List Name) :
    Std.HashMap Name (Array Name) := Id.run do
  let moduleNames := env.header.moduleNames
  let mut declarers : Std.HashMap Name (Array Name) := {}
  let mut moduleIdx := 0
  for data in env.header.moduleData do
    let moduleName := moduleNames[moduleIdx]!
    moduleIdx := moduleIdx + 1
    if targetModules.contains moduleName then
      for declName in data.constNames do
        declarers := declarers.insert declName ((declarers.getD declName #[]).push moduleName)
  return declarers

/-- Each root module's entry, read from the build. Its imports are those its
`.olean` header lists, which are the modules `importModules` loads for it, kept
when they belong to the root package; whatever else it imports, the dependency
digest covers. Its uses are the other root modules that declare a name its
declarations refer to, every one of them for a name several declare, since
crafted `.olean` bytes can refer to a name outside the module's imports. A module
that refers to a name the build does not hold gets no digest, so no record covers
it, and so does one holding a copy of a shared name other than the copy the build
keeps: a full replay checks only the kept copy, and the other becomes the one a
build keeps once the kept copy is gone. -/
def autoformAuditReplayEntries (env : Environment) (copies : Std.HashMap Name (Array ConstantInfo))
    (targetModules : List Name) (declarers : Std.HashMap Name (Array Name)) (digests : Std.HashMap Name String) :
    Array (Name × AutoformAuditReplayEntry) := Id.run do
  let moduleNames := env.header.moduleNames
  let kept := autoformAuditKeptCopies env copies
  let mut entries : Array (Name × AutoformAuditReplayEntry) := #[]
  let mut moduleIdx := 0
  for data in env.header.moduleData do
    let moduleName := moduleNames[moduleIdx]!
    moduleIdx := moduleIdx + 1
    unless targetModules.contains moduleName do
      continue
    let mut imports : Std.HashSet Name := {}
    for imported in data.imports do
      if targetModules.contains imported.module then
        imports := imports.insert imported.module
    let mut uses : Std.HashSet Name := {}
    let mut shared : Std.HashSet Name := {}
    let mut noDigest := false
    for info in data.constants do
      let isKept (held : ConstantInfo) : Bool := held.levelParams == info.levelParams &&
        held.type == info.type && held.value? (allowOpaque := true) == info.value? (allowOpaque := true)
      if copies.contains info.name && !(env.find? info.name).any isKept then
        noDigest := true
      for used in info.type.getUsedConstants ++ ((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] do
        unless env.contains used do
          noDigest := true
        if copies.contains used then
          shared := shared.insert used
        for holder in declarers.getD used #[] do
          if holder != moduleName then
            uses := uses.insert holder
    let pins := (autoformAuditSortNames shared).filterMap fun declName => (kept.get? declName).map (declName, ·)
    entries := entries.push (moduleName,
      { digest := if noDigest then "" else digests.getD moduleName "", imports := autoformAuditSortNames imports,
        uses := autoformAuditSortNames uses, pins })
  return entries

/-- For each name that more than one root module declares, the root modules that
declare it, which a record covers together or not at all. A full replay checks
only the copy the build keeps, so a covered module's copy cannot stand for an
uncovered one's: that one may be the copy kept, and unchecked. -/
def autoformAuditSharedGroups (declarers : Std.HashMap Name (Array Name)) : Array (Array Name) :=
  declarers.fold (fun found _ held => if held.size > 1 then found.push held else found) #[]

/-- The root modules a record from main covers: a module whose digest, root
imports, uses and pins are the record's, whose pinned root modules' digests are
the record's too, and whose root imports and uses it covers. Uses can point
either way in the import order, so modules leave the set until every one left
has its imports and uses in it, and every group from `autoformAuditSharedGroups`
is in it whole or not at all. -/
def autoformAuditCovered (input : AutoformAuditReplayInput) (entries : Array (Name × AutoformAuditReplayEntry))
    (groups : Array (Array Name)) : Std.HashSet Name := Id.run do
  let some (recordDependencies, record) := input.record | return {}
  if recordDependencies != input.dependencies then
    return {}
  let mut covered : Std.HashSet Name := {}
  for (moduleName, entry) in entries do
    let some recorded := record.get? moduleName | continue
    let pinsHold := entry.pins.all fun (_, kept) =>
      match input.digests.get? kept with
      | some digest => (record.get? kept).any (·.digest == digest)
      | none => true
    if !entry.digest.isEmpty && recorded == entry && pinsHold then
      covered := covered.insert moduleName
  for _ in [0:entries.size] do
    let mut changed := false
    for (moduleName, entry) in entries do
      if covered.contains moduleName && !(entry.imports.all covered.contains && entry.uses.all covered.contains) then
        covered := covered.erase moduleName
        changed := true
    for declarers in groups do
      if declarers.any (!covered.contains ·) && declarers.any covered.contains then
        covered := declarers.foldl (·.erase ·) covered
        changed := true
    unless changed do
      break
  return covered

/-- The record of this run, one line of JSON: what a later pull request reads
when main's audit job uploads it after a full replay. -/
def autoformAuditRecordJson (input : AutoformAuditReplayInput) (entries : Array (Name × AutoformAuditReplayEntry)) :
    String :=
  Json.compress <| Json.mkObj [
    ("format", toJson (1 : Nat)),
    ("dependencies", toJson input.dependencies),
    ("modules", Json.arr <| entries.map fun (moduleName, entry) => Json.arr #[autoformAuditNameJson moduleName,
      Json.mkObj [
        ("digest", toJson entry.digest),
        ("imports", Json.arr (entry.imports.map autoformAuditNameJson)),
        ("uses", Json.arr (entry.uses.map autoformAuditNameJson)),
        ("pins", Json.arr <| entry.pins.map fun (declName, kept) =>
          Json.arr #[autoformAuditNameJson declName, autoformAuditNameJson kept])]])]

-- `Lean.Environment.replay` is deprecated from v4.34 in favor of the kernel
-- environment's; it keeps one spelling for every supported toolchain.
set_option linter.deprecated false in
/-- Send every root constant through the kernel again, on top of a fresh import of
the other modules, throw `failure` if the kernel rejects one, and return this
run's record. The axiom walk trusts whatever the oleans hold, and a root
`run_cmd` can add a declaration with kernel checking off. Call this last:
replaying a constant that reaches `Lean.reduceBool` or `Lean.reduceNat` runs
compiled project code, and the axiom check refuses every such constant, since
both depend on `Lean.trustCompiler`. -/
def autoformAuditKernelReplay (env : Environment) (targetModules : List Name) (isRoot : Name → Bool)
    (copies : Std.HashMap Name (Array ConstantInfo)) (replay : AutoformAuditReplayInput)
    (failure : MessageData) : CommandElabM String := do
  let moduleNames := env.header.moduleNames
  let declarers := autoformAuditRootDeclarers env targetModules
  let entries := autoformAuditReplayEntries env copies targetModules declarers replay.digests
  let covered := autoformAuditCovered replay entries (autoformAuditSharedGroups declarers)
  -- A module a record covers loads with the others, unchecked; it imports only
  -- modules outside the root package and other covered modules.
  let baseImports := moduleNames.filterMap fun moduleName =>
    if targetModules.contains moduleName && !covered.contains moduleName then none
    else some ({ module := moduleName } : Import)
  -- What a covered module declares is in `base` already, and every other root
  -- module that declares it is covered too.
  let heldByCovered (declName : Name) : Bool := (declarers.getD declName #[]).any covered.contains
  let mut rootConstants : Std.HashMap Name ConstantInfo := {}
  for (declName, info) in env.constants do
    if isRoot declName && !heldByCovered declName then
      rootConstants := rootConstants.insert declName info
  let replayed ← (do
      let base ← importModules baseImports {} (loadExts := false)
      discard <| Lean.Environment.replay rootConstants base : IO Unit).toBaseIO
  if let .error error := replayed then
    logError m!"kernel replay of the root package failed: {error}"
    throwError failure
  let rootModules := entries.size
  if let some problem := replay.unreadable then
    logInfo m!"kernel replay: all {rootModules} root module(s) replayed, since main's record cannot be read: {problem}"
  else if replay.record.isNone then
    logInfo m!"kernel replay: all {rootModules} root module(s) replayed"
  else
    logInfo m!"kernel replay: {rootModules - covered.size} root module(s) replayed, {covered.size} covered by main's record of a full replay"
  return autoformAuditRecordJson replay entries

/-- The strict audit of the modules in `moduleJson`. Every root-package
declaration must be safe and depend on no axiom but `propext`,
`Classical.choice` and `Quot.sound`. Each target in `tableJson`, a `lean:` name
of the strict policy's assumption contract, must be a declaration of the build:
the root scan covers those in the root package, and any other gets the same
safety and axiom checks. A target that resolves to a wanted placeholder, or to a
public alias of one, passes as wanted only when its article's state is one a
placeholder may back. Last, the root package must pass the kernel replay. -/
def autoformAuditStrict (moduleJson tableJson replayJson : String) : CommandElabM Unit := do
  let targetModules ← match autoformAuditReadModules moduleJson with
    | .ok modules => pure modules
    | .error message => throwError "cannot read the module list: {message}"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets ← match autoformAuditReadTargets tableJson with
    | .ok targets => pure targets
    | .error message => throwError "cannot read the target table: {message}"
  let replay ← match autoformAuditReadReplay replayJson with
    | .ok replay => pure replay
    | .error message => throwError "cannot read the replay input: {message}"
  let env ← autoformAuditImportBuild targetModules
  let copies := autoformAuditSharedCopies env
  let axiomCache ← IO.mkRef ({} : Std.HashMap Name (Array Name))
  let axiomsOf := autoformAuditAxiomsOf env copies axiomCache
  let rootNames := autoformAuditRootNames env targetModules
  let isRoot := rootNames.contains
  let mut errors : Array MessageData := #[]
  let mut checked : Nat := 0
  let mut badSafety : Array Name := #[]
  let mut badAxioms : Array (Name × Name) := #[]
  for (declName, info) in env.constants do
    if isRoot declName && !autoformAuditCompiledCopy declName info &&
        !autoformAuditCtorIdxImpl env declName info then
      checked := checked + 1
      if autoformAuditUnsafeOrPartial env declName info then
        badSafety := badSafety.push declName
      for usedAxiom in (← axiomsOf declName) do
        unless allowed.contains usedAxiom do
          badAxioms := badAxioms.push (declName, usedAxiom)
  let wanted := autoformAuditWantedIndex env isRoot
  let mut wantedLines : Array MessageData := #[]
  for (declName, article, state, mayBeWanted) in targets do
    match autoformAuditResolve env wanted declName with
    | .error 0 =>
      errors := errors.push m!"{declName} [{article}] is not a declaration of the Lean build; fix the article's lean: name or build the module that declares it"
    | .error count =>
      errors := errors.push m!"{declName} [{article}] names a wanted placeholder in each of {count} modules; give them different names"
    | .ok (resolved, info) =>
      -- A wanted placeholder, or a public alias of one, defers its proof or construction.
      if let some head := autoformAuditWantedHead info.type then
        if !mayBeWanted then
          errors := errors.push m!"{declName} [{article}] is a wanted placeholder ({head}), which defers its proof or construction, so it cannot back an article recorded as {state}"
        else unless badSafety.contains resolved || badAxioms.any (·.1 == resolved) do
          wantedLines := wantedLines.push m!"wanted: {declName} [{article}]"
        continue
      -- No article states a compiled copy or a `ctorIdx._impl`, and the root scan skips them, so a
      -- target that names one, in or outside the root package, is refused here and checked no further.
      if autoformAuditCompiledCopy declName info then
        errors := errors.push m!"{declName} [{article}] is Lean's compiled copy of a recursive definition; name the definition itself"
        continue
      if autoformAuditCtorIdxImpl env declName info then
        errors := errors.push m!"{declName} [{article}] is Lean's compiled implementation of {declName.getPrefix}; name the definition itself"
        continue
      unless isRoot declName do
        if autoformAuditUnsafeOrPartial env declName info then
          errors := errors.push m!"{declName} [{article}] is outside the root package and is unsafe or partial"
        for usedAxiom in (← axiomsOf declName) do
          if autoformAuditCycleRoot.isPrefixOf usedAxiom then
            errors := errors.push (autoformAuditCycleError env copies (← axiomCache.get)
              m!"{declName} [{article}] is outside the root package and" usedAxiom)
          else if (env.find? usedAxiom).isNone then
            errors := errors.push m!"{declName} [{article}] is outside the root package and depends on {usedAxiom}, which no module of the build declares"
          else unless allowed.contains usedAxiom do
            errors := errors.push m!"{declName} [{article}] is outside the root package and depends on unexpected axiom {usedAxiom}"
  for line in wantedLines do
    logInfo line
  for declName in badSafety do
    logError m!"unsafe or partial declaration: {declName}"
  for (declName, usedAxiom) in badAxioms do
    if autoformAuditCycleRoot.isPrefixOf usedAxiom then
      logError (autoformAuditCycleError env copies (← axiomCache.get) m!"{declName}" usedAxiom)
    else if (env.find? usedAxiom).isNone then
      logError m!"{declName} depends on {usedAxiom}, which no module of the build declares"
    else
      logError m!"{declName} depends on unexpected axiom {usedAxiom}"
  for error in errors do
    logError error
  if checked == 0 then
    throwError "kernel-trust audit found no root-package declarations"
  unless badSafety.isEmpty && badAxioms.isEmpty && errors.isEmpty do
    logInfo m!"kernel replay of the root package skipped: it runs once every other check passes"
    throwError "root-package declarations failed the kernel-trust audit"
  let record ← autoformAuditKernelReplay env targetModules isRoot copies replay "root-package declarations failed the kernel-trust audit"
  -- The audit step keeps the record only from the line just before the success line.
  logInfo m!"replay record: {record}"
  logInfo m!"kernel trust clean ({checked} root-package declaration(s) audited)"

/-- The open-statement audit of the modules in `moduleJson`. The strict audit's
rules hold with one exception: a theorem that an open article in `articleJson`
names may keep `sorry` in its proof. Whatever reaches such a statement is
reported as conditional on it, and must belong to an article whose Markdown
dependencies reach it. -/
def autoformAuditOpen (moduleJson articleJson replayJson : String) : CommandElabM Unit := do
  let targetModules ← match autoformAuditReadModules moduleJson with
    | .ok modules => pure modules
    | .error message => throwError "cannot read the module list: {message}"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let articles ← match autoformOpenAuditReadArticles articleJson with
    | .ok articles => pure articles
    | .error message => throwError "cannot read the article table: {message}"
  let replay ← match autoformAuditReadReplay replayJson with
    | .ok replay => pure replay
    | .error message => throwError "cannot read the replay input: {message}"
  let env ← autoformAuditImportBuild targetModules
  let copies := autoformAuditSharedCopies env
  let axiomCache ← IO.mkRef ({} : Std.HashMap Name (Array Name))
  let axiomsOf := autoformAuditAxiomsOf env copies axiomCache
  let rootNames := autoformAuditRootNames env targetModules
  let isRoot := rootNames.contains
  let mut errors : Array MessageData := #[]
  let mut openSet : Std.HashSet Name := {}
  for (declName, _, isOpen, _) in articles do
    if isOpen && isRoot declName then
      if let some (.thmInfo _) := env.find? declName then
        openSet := openSet.insert declName
  let mut roots : Array Name := #[]
  for (declName, info) in env.constants do
    if isRoot declName && !autoformAuditCompiledCopy declName info &&
        !autoformAuditCtorIdxImpl env declName info then
      roots := roots.push declName
  roots := roots.qsort Name.lt
  let mut hitCache : Std.HashMap Name (Array Name) := {}
  -- Declarations with an error, and those resting on one, get no info line that
  -- reads as a clean result.
  let mut failed : Std.HashSet Name := {}
  let mut brokenCache : Std.HashMap Name Bool := {}
  for declName in roots do
    let some info := env.find? declName | continue
    let reported := errors.size
    if autoformAuditUnsafeOrPartial env declName info then
      errors := errors.push m!"unsafe or partial declaration: {declName}"
    let usedAxioms ← axiomsOf declName
    for usedAxiom in usedAxioms do
      if autoformAuditCycleRoot.isPrefixOf usedAxiom then
        errors := errors.push (autoformAuditCycleError env copies (← axiomCache.get) m!"{declName}" usedAxiom)
      else if (env.find? usedAxiom).isNone then
        errors := errors.push m!"{declName} depends on {usedAxiom}, which no module of the build declares"
      else unless usedAxiom == ``sorryAx || allowed.contains usedAxiom do
        errors := errors.push m!"{declName} depends on unexpected axiom {usedAxiom}"
    let typeConstants := info.type.getUsedConstants
    -- Values are read by kind: `ConstantInfo.value?` hides theorem proofs by
    -- default, and a hidden proof would pass this check vacuously.
    let valueConstants := match info with
      | .thmInfo val => val.value.getUsedConstants
      | .defnInfo val => val.value.getUsedConstants
      | .opaqueInfo val => val.value.getUsedConstants
      | _ => #[]
    if typeConstants.contains ``sorryAx then
      errors := errors.push m!"{declName} has sorry in its statement; state the claim in full and keep sorry only in the proof"
    else if valueConstants.contains ``sorryAx && !openSet.contains declName then
      errors := errors.push m!"{declName} contains sorry but is not an open statement: only a theorem that an open article's lean: names may keep a sorry, written directly in its own proof, not in a helper, where clause or definition; Lean compiles a recursive proof into auxiliaries such as _f and _unary, so a recursive open statement's proof must be exactly sorry"
    let mut external : Array Name := #[]
    for used in typeConstants ++ valueConstants do
      if used == ``sorryAx || isRoot used || external.contains used then
        continue
      external := external.push used
      if (← axiomsOf used).contains ``sorryAx then
        errors := errors.push m!"{declName} uses {used}, which is outside the root package and depends on sorry"
    let (hits, cache) := Id.run ((autoformOpenAuditOpenHits env copies isRoot openSet
      (autoformAuditBlockOf env declName)).run hitCache)
    hitCache := cache
    if errors.size == reported && usedAxioms.contains ``sorryAx && hits.isEmpty then
      errors := errors.push m!"{declName} depends on sorry outside every declared open statement"
    if errors.size != reported then
      failed := failed.insert declName
  let mut openCount : Nat := 0
  let mut conditionalCount : Nat := 0
  let mut statusLines : Array MessageData := #[]
  let wanted := autoformAuditWantedIndex env isRoot
  for (declName, article, isOpen, allowedOpen, state, mayBeWanted) in articles do
    let reported := errors.size
    match autoformAuditResolve env wanted declName with
    | .error 0 =>
      errors := errors.push m!"{declName} [{article}] is not a declaration of the Lean build; fix the article's lean: name or build the module that declares it"
    | .error count =>
      errors := errors.push m!"{declName} [{article}] names a wanted placeholder in each of {count} modules; give them different names"
    | .ok (resolved, info) =>
      -- As in the strict probe, a wanted placeholder or a public alias of one gets the wanted rule.
      if let some head := autoformAuditWantedHead info.type then
        if !mayBeWanted then
          errors := errors.push m!"{declName} [{article}] is a wanted placeholder ({head}), which defers its proof or construction, so it cannot back an article recorded as {state}"
        else
          let (reachesFailed, cache) := Id.run ((autoformOpenAuditReachesFailed env copies isRoot openSet failed
            (autoformAuditBlockOf env resolved)).run brokenCache)
          brokenCache := cache
          unless failed.contains resolved || reachesFailed do
            statusLines := statusLines.push m!"wanted: {declName} [{article}]"
        continue
      -- As in the strict probe, a target that names a compiled copy or a `ctorIdx._impl` is refused
      -- and checked no further.
      if autoformAuditCompiledCopy declName info then
        errors := errors.push m!"{declName} [{article}] is Lean's compiled copy of a recursive definition; name the definition itself"
        continue
      if autoformAuditCtorIdxImpl env declName info then
        errors := errors.push m!"{declName} [{article}] is Lean's compiled implementation of {declName.getPrefix}; name the definition itself"
        continue
      if !isRoot declName then
        if autoformAuditUnsafeOrPartial env declName info then
          errors := errors.push m!"{declName} [{article}] is outside the root package and is unsafe or partial"
        for usedAxiom in (← axiomsOf declName) do
          if autoformAuditCycleRoot.isPrefixOf usedAxiom then
            errors := errors.push (autoformAuditCycleError env copies (← axiomCache.get)
              m!"{declName} [{article}] is outside the root package and" usedAxiom)
          else if (env.find? usedAxiom).isNone then
            errors := errors.push m!"{declName} [{article}] is outside the root package and depends on {usedAxiom}, which no module of the build declares"
          else if usedAxiom == ``sorryAx then
            errors := errors.push m!"{declName} [{article}] is outside the root package and depends on sorry"
          else unless allowed.contains usedAxiom do
            errors := errors.push m!"{declName} [{article}] is outside the root package and depends on unexpected axiom {usedAxiom}"
        if errors.size == reported then
          statusLines := statusLines.push m!"sorry-free: {declName} [{article}]"
      else
        let block := autoformAuditBlockOf env declName
        let (hits, cache) := Id.run ((autoformOpenAuditOpenHits env copies isRoot openSet block).run hitCache)
        hitCache := cache
        let (reachesFailed, cache) := Id.run
          ((autoformOpenAuditReachesFailed env copies isRoot openSet failed block).run brokenCache)
        brokenCache := cache
        let broken := failed.contains declName || reachesFailed
        let undeclared := hits.filter (fun hit => !allowedOpen.contains hit)
        unless undeclared.isEmpty do
          errors := errors.push m!"{declName} [{article}] rests on open statement(s) {autoformOpenAuditNameList undeclared}, which its article's Markdown dependencies do not reach; add the dependency to the article or stop using them"
        if openSet.contains declName then
          unless isOpen do
            errors := errors.push m!"{declName} [{article}] is an open statement, but its article records it as proved"
          openCount := openCount + 1
          let ownSorry := match info with
            | .thmInfo val => val.value.getUsedConstants.contains ``sorryAx
            | _ => false
          if errors.size == reported && !broken then
            if ownSorry then
              statusLines := statusLines.push m!"open statement (proof is sorry): {declName} [{article}]"
            else if (← axiomsOf declName).contains ``sorryAx then
              statusLines := statusLines.push m!"open statement (proof depends on sorry elsewhere): {declName} [{article}]"
            else
              statusLines := statusLines.push m!"open statement (proof is sorry-free; restate it if retracted, then record proof: formalized): {declName} [{article}]"
        else if !hits.isEmpty then
          conditionalCount := conditionalCount + 1
          if errors.size == reported && !broken then
            statusLines := statusLines.push m!"conditional: {declName} [{article}] rests on open statement(s) {autoformOpenAuditNameList hits}"
        else unless (← axiomsOf declName).contains ``sorryAx do
          if errors.size == reported && !broken then
            statusLines := statusLines.push m!"sorry-free: {declName} [{article}]"
  if roots.isEmpty || !errors.isEmpty then
    for line in statusLines do
      logInfo line
    for error in errors do
      logError error
    if roots.isEmpty then
      throwError "open-statement audit found no root-package declarations"
    logInfo m!"kernel replay of the root package skipped: it runs once every other check passes"
    throwError "root-package declarations failed the open-statement audit"
  -- The replay names only the first declaration it rejects, so after a failure
  -- no article gets a line that reads as a clean result.
  let record ← autoformAuditKernelReplay env targetModules isRoot copies replay "root-package declarations failed the open-statement audit"
  for line in statusLines do
    logInfo line
  -- The audit step keeps the record only from the line just before the success line.
  logInfo m!"replay record: {record}"
  logInfo m!"kernel trust clean except declared open statements ({roots.size} root-package declaration(s) audited; {openCount} open statement(s), {conditionalCount} conditional declaration(s))"
"""


if __name__ == "__main__":
    raise SystemExit(main())
