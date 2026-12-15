from __future__ import annotations

import io
import json
import os
import random
import re
import shutil
import subprocess
import sys
import tarfile
from pathlib import Path, PurePosixPath
from types import ModuleType

import pytest

from autoform_cli import status

from tests.audit_fixture import (
    _TEMPLATE,
    _WORKFLOW,
    _audit_step,
    _ends_with_the_success_line,
    _load_helper,
    _run,
    _run_probe,
    _write,
)
from tests.conftest import _SKELETON_FIXTURE, _lean_toolchain_available


_PROBE_SOURCE = Path("autoform_cli/probes/audit_probe.lean")
# The toolchain the real-Lean CI job installs.
_TOOLCHAIN = (_SKELETON_FIXTURE / "lean-toolchain").read_text(encoding="utf-8").strip() + "\n"
# Under AUTOFORM_REQUIRE_REAL_LEAN_TESTS=1 this raises instead of returning False.
_REAL_LEAN = _lean_toolchain_available()


@pytest.fixture
def helper(repo_root: Path) -> ModuleType:
    return _load_helper(repo_root)


def _metadata(
    module: str, *, declarations: dict[str, object] | None = None, imports: tuple[str, ...] = ()
) -> bytes:
    return json.dumps(
        {
            "decls": declarations if declarations is not None else {"proof": []},
            # Lean writes each import as [module, isPrivate, isAll, isMeta].
            "directImports": [[name, False, False, False] for name in imports],
            "module": module,
            "references": {},
            "version": 5,
        },
        separators=(",", ":"),
    ).encode()


def _trace(module: str, package: str = "Fixture") -> bytes:
    return json.dumps(
        {
            "synthetic": False,
            "inputs": [
                ["Module.name: " + module, "hash"],
                ["Package.id?: (some " + package + ")", "hash"],
            ],
        },
        separators=(",", ":"),
    ).encode()


def _module_members(
    module: str, *, package: str = "Fixture", imports: tuple[str, ...] = (), library: str = "./lib/lean/"
) -> list[tuple[str, bytes]]:
    stem = library + module.replace(".", "/")
    return [
        (f"{stem}.ilean", _metadata(module, imports=imports)),
        (f"{stem}.olean", b"olean"),
        (f"{stem}.trace", _trace(module, package)),
    ]


def _archive(path: Path, members: list[tuple[str, bytes | None]]) -> Path:
    with tarfile.open(path, "w:gz") as packed:
        for name, content in members:
            info = tarfile.TarInfo(name)
            if content is None:
                info.type = tarfile.SYMTYPE
                info.linkname = "elsewhere"
                packed.addfile(info)
            else:
                info.size = len(content)
                packed.addfile(info, io.BytesIO(content))
    return path


def test_root_package_comes_from_top_level_evaluated_config(
    helper: ModuleType, tmp_path: Path
) -> None:
    config = tmp_path / "evaluated.toml"
    _write(
        config,
        'name = "RootPackage"\nversion = "0.1.0"\n\n[[lean_lib]]\nname = "TargetName"\n',
    )

    assert helper.root_package_from_config(config) == "RootPackage"


@pytest.mark.parametrize(
    "text",
    [
        "version = \"0.1.0\"\n",
        'name = "One"\nname = "Two"\n',
        'name = "bad name"\n',
        '[[lean_lib]]\nname = "OnlyTarget"\n',
    ],
)
def test_invalid_evaluated_config_fails_closed(
    helper: ModuleType, tmp_path: Path, text: str
) -> None:
    config = tmp_path / "evaluated.toml"
    _write(config, text)

    with pytest.raises(helper.AuditInputError, match="root package name|package name"):
        helper.root_package_from_config(config)


def test_archive_modules_are_sorted_and_passed_to_the_probe(helper: ModuleType, tmp_path: Path) -> None:
    archive = _archive(
        tmp_path / "root.tgz",
        [*_module_members("Fixture.Basic"), *_module_members("Fixture")],
    )

    modules = helper.modules_from_archive(archive, "Fixture")
    probe = helper.render_probe(modules)

    assert modules == ("Fixture", "Fixture.Basic")
    # The probe loads the build itself, so Lean runs none of its initializers.
    assert "import Fixture" not in probe
    assert _modules(probe) == [["Fixture"], ["Fixture", "Basic"]]


@pytest.mark.parametrize("character", [chr(0x7F), chr(0x85), chr(0xDCFF)])
def test_module_names_with_control_characters_or_lone_surrogates_are_refused(
    helper: ModuleType, character: str
) -> None:
    # Such a component would reach the probe's Lean source as it is.
    with pytest.raises(helper.AuditInputError, match="invalid module name"):
        helper._module_parts(f"Fixture.«{character}»", "lib/lean/Fixture.ilean")


def test_both_probes_spell_names_outside_the_basic_multilingual_plane(helper: ModuleType, tmp_path: Path) -> None:
    # Lean reads a JSON surrogate pair such as \ud835\udd3d as two NUL characters.
    strict = _contract_file(tmp_path / "strict.json", _contract(_article("f", ["Fixture.𝔽"]), open_statements=False))
    open_ = _contract_file(
        tmp_path / "open.json", _contract(_article("f", ["Fixture.𝔽"], is_open=True, allowed=["Fixture.𝔽"]))
    )
    for probe in (
        helper.render_probe(("Fixture.𝔽",), helper.load_target_contract(strict)),
        helper.render_open_probe(("Fixture.𝔽",), helper.load_assumption_contract(open_)),
    ):
        _, modules, table, _ = _arguments(probe)
        assert modules == [["Fixture", "𝔽"]]
        assert table[0][0] == ["Fixture", "𝔽"]
        assert "\\ud835" not in probe


def _arguments(probe: str) -> tuple[str, object, object, object]:
    """The audit a rendered probe's last line runs, and the module list, table and replay input it passes."""

    last = probe.rstrip("\n").rpartition("\n")[2]
    call = re.fullmatch(r'run_cmd (\w+) ("(?:[^"\\]|\\.)*") ("(?:[^"\\]|\\.)*") ("(?:[^"\\]|\\.)*")', last)
    assert call is not None and probe.endswith(f"{last}\n")
    entry, modules, table, replay = call.groups()
    return entry, json.loads(json.loads(modules)), json.loads(json.loads(table)), json.loads(json.loads(replay))


def _modules(probe: str) -> object:
    """The JSON module list a rendered probe decodes."""

    return _arguments(probe)[1]


def test_the_helper_carries_the_probe_source_verbatim(helper: ModuleType, repo_root: Path) -> None:
    source = (repo_root / _PROBE_SOURCE).read_text(encoding="utf-8")

    assert helper._PROBE == source, "the helper's copy of the probe is stale; run python3 scripts/sync_audit_probe.py"


def _toolchain_installed(pinned: str) -> bool:
    """Whether `lean`, run in a directory pinned to *pinned*, runs that toolchain without a download."""

    elan = shutil.which("elan")
    if elan is None:
        # Without elan, `lean` ignores lean-toolchain files.
        version = subprocess.run(["lean", "--version"], capture_output=True, text=True, timeout=30, check=False)
        return f"version {pinned.rpartition(':v')[2]}," in version.stdout
    listed = subprocess.run([elan, "toolchain", "list"], capture_output=True, text=True, timeout=30, check=False)
    return any(line.split()[:1] == [pinned] for line in listed.stdout.splitlines())


@pytest.mark.skipif(not _REAL_LEAN, reason="needs lake and the fixture's Lean toolchain")
@pytest.mark.parametrize("fixture", ["skeleton-project", "library-project"])
def test_the_probe_source_elaborates_cleanly_on_each_fixture_toolchain(
    repo_root: Path, tmp_path: Path, fixture: str
) -> None:
    # The probe imports only the toolchain's Lean, so Lean checks its source with no project.
    pinned = (repo_root / "tests/fixtures" / fixture / "lean-toolchain").read_text(encoding="utf-8")
    if not _toolchain_installed(pinned.strip()):
        if os.environ.get("AUTOFORM_REQUIRE_REAL_LEAN_TESTS") == "1":
            pytest.fail(f"{pinned.strip()} is not installed")
        pytest.skip(f"{pinned.strip()} is not installed")
    _write(tmp_path / "lean-toolchain", pinned)
    shutil.copyfile(repo_root / _PROBE_SOURCE, tmp_path / "audit_probe.lean")
    without = {key: value for key, value in os.environ.items() if key not in {"LEAN_PATH", "AUTOFORM_AUDIT_LEAN_PATH"}}

    run = subprocess.run(
        ["lean", "audit_probe.lean"], cwd=tmp_path, env=without, capture_output=True, text=True, timeout=300
    )

    # No error or warning, the v4.34 deprecation included.
    assert (run.returncode, run.stdout) == (0, ""), run.stdout + run.stderr


@pytest.mark.skipif(not _REAL_LEAN, reason="needs lake and the fixture's Lean toolchain")
def test_both_probes_read_more_modules_than_lean_compiles_in_a_list(helper: ModuleType, tmp_path: Path) -> None:
    # Lean's code generator gives up on a list literal of more than about 1,500
    # names. Outside the audit step, each probe reads its module list and then
    # stops at its first check.
    _write(tmp_path / "lean-toolchain", _TOOLCHAIN)
    modules = tuple(f"Fixture.M{index}" for index in range(3000))
    without = {key: value for key, value in os.environ.items() if key not in {"LEAN_PATH", "AUTOFORM_AUDIT_LEAN_PATH"}}
    probe = tmp_path / "probe.lean"
    for text in (helper.render_probe(modules), helper.render_open_probe(modules, ())):
        probe.write_text(text, encoding="utf-8")
        run = subprocess.run(
            ["lean", str(probe)], cwd=tmp_path, env=without, capture_output=True, text=True, timeout=180
        )
        assert "AUTOFORM_AUDIT_LEAN_PATH is not set" in run.stdout, run.stdout + run.stderr


@pytest.mark.parametrize(
    ("members", "message"),
    [
        ([], "contains no ILean artifacts"),
        ([("./lib/lean/Fixture.ilean", b"not json")], "malformed ILean metadata"),
        ([("../Fixture.ilean", _metadata("Fixture"))], "unsafe ILean archive member path"),
        ([("./lib/lean/Fixture.ilean", None)], "not a regular file"),
        (
            [
                *_module_members("Fixture"),
                ("./other/Fixture.ilean", _metadata("Fixture")),
                ("./other/Fixture.olean", b"olean"),
                ("./other/Fixture.trace", _trace("Fixture")),
            ],
            "duplicate ILean artifacts",
        ),
        (
            [("./lib/lean/Wrong.ilean", _metadata("Fixture"))],
            "does not match its archive path",
        ),
    ],
)
@pytest.mark.parametrize("reverse", [False, True])
def test_archive_validation_fails_closed(
    helper: ModuleType,
    tmp_path: Path,
    members: list[tuple[str, bytes | None]],
    message: str,
    reverse: bool,
) -> None:
    archive = _archive(tmp_path / "root.tgz", members[::-1] if reverse else members)

    with pytest.raises(helper.AuditInputError, match=message):
        helper.modules_from_archive(archive, "Fixture")


def test_orphan_ilean_cannot_resolve_from_dependency(helper: ModuleType, tmp_path: Path) -> None:
    archive = _archive(
        tmp_path / "root.tgz",
        [("./lib/lean/Dependency.ilean", _metadata("Dependency"))],
    )

    with pytest.raises(helper.AuditInputError, match="no matching OLean"):
        helper.modules_from_archive(archive, "Fixture")


def test_orphan_olean_cannot_load_as_a_dependency(helper: ModuleType, tmp_path: Path) -> None:
    # Without an ILean the module is not on the list, so a root module that
    # imported it would load it as a dependency, unscanned and unreplayed.
    archive = _archive(
        tmp_path / "root.tgz",
        [*_module_members("Fixture"), ("./lib/lean/Planted.olean", b"olean")],
    )

    with pytest.raises(helper.AuditInputError, match="OLean artifact has no matching ILean: lib/lean/Planted.olean"):
        helper.modules_from_archive(archive, "Fixture")


def test_unpack_writes_only_each_module_s_olean_files(helper: ModuleType, tmp_path: Path) -> None:
    # The audit job loads the root package from these files, on a runner that
    # never built it; nothing else in the archive reaches the probe.
    parts = [
        ("./lib/lean/Fixture/Basic.olean.server", b"server"),
        ("./lib/lean/Fixture/Basic.olean.private", b"private"),
        ("./ir/Fixture/Basic.c", b"c"),
        ("./lib/lean/Fixture/Basic.olean.hash", b"hash"),
    ]
    archive = _archive(tmp_path / "root.tgz", [*_module_members("Fixture"), *_module_members("Fixture.Basic"), *parts])
    unpacked = tmp_path / "unpacked"

    assert helper.modules_from_archive(archive, "Fixture", unpacked) == ("Fixture", "Fixture.Basic")
    assert _written(unpacked) == {
        "Fixture.olean": b"olean",
        "Fixture/Basic.olean": b"olean",
        "Fixture/Basic.olean.server": b"server",
        "Fixture/Basic.olean.private": b"private",
    }


def _written(directory: Path) -> dict[str, bytes]:
    return {path.relative_to(directory).as_posix(): path.read_bytes() for path in directory.rglob("*") if path.is_file()}


def test_unpack_writes_each_module_at_its_own_path_whatever_the_library_directory(
    helper: ModuleType, tmp_path: Path
) -> None:
    # Lake lets a package move its library directory (`leanLibDir`); the probe's
    # search path starts at the unpacked directory itself.
    members = [*_module_members("Fixture", library="./custom/lib/"), *_module_members("Fixture.Basic", library="./custom/lib/")]
    archive = _archive(tmp_path / "root.tgz", members)
    unpacked = tmp_path / "unpacked"

    assert helper.modules_from_archive(archive, "Fixture", unpacked) == ("Fixture", "Fixture.Basic")
    assert _written(unpacked) == {"Fixture.olean": b"olean", "Fixture/Basic.olean": b"olean"}


def test_an_ilean_outside_the_library_directory_is_refused(helper: ModuleType, tmp_path: Path) -> None:
    # Its path ends in the module it names, but the .olean beside it is the
    # build of Fixture.Mathlib.Logic.Basic, which Lean would load under that
    # name when a root module imports it: off the module list, so unscanned and
    # unreplayed. `lake pack` puts every module under one library directory.
    members = [
        *_module_members("Fixture.Main", imports=("Fixture.Mathlib.Logic.Basic",)),
        ("./lib/lean/Fixture/Mathlib/Logic/Basic.ilean", _metadata("Mathlib.Logic.Basic")),
        ("./lib/lean/Fixture/Mathlib/Logic/Basic.olean", b"olean"),
        ("./lib/lean/Fixture/Mathlib/Logic/Basic.trace", _trace("Mathlib.Logic.Basic")),
    ]
    archive = _archive(tmp_path / "root.tgz", members)

    message = "is not under lib/lean, the library directory of the archive's other ILeans"
    with pytest.raises(helper.AuditInputError, match=message):
        helper.modules_from_archive(archive, "Fixture", tmp_path / "unpacked")
    assert not (tmp_path / "unpacked").exists()


def test_an_olean_part_needs_its_olean(helper: ModuleType, tmp_path: Path) -> None:
    archive = _archive(
        tmp_path / "root.tgz",
        [*_module_members("Fixture"), ("./lib/lean/Planted.olean.private", b"private")],
    )

    message = "OLean part has no matching OLean: lib/lean/Planted.olean.private"
    with pytest.raises(helper.AuditInputError, match=message):
        helper.modules_from_archive(archive, "Fixture", tmp_path / "unpacked")


def test_unpack_replaces_no_file(helper: ModuleType, tmp_path: Path) -> None:
    archive = _archive(tmp_path / "root.tgz", _module_members("Fixture"))
    unpacked = tmp_path / "unpacked"
    _write(unpacked / "Fixture.olean", "already here")

    with pytest.raises(FileExistsError):
        helper.modules_from_archive(archive, "Fixture", unpacked)
    assert (unpacked / "Fixture.olean").read_text(encoding="utf-8") == "already here"


def _toolchain_library(path: Path) -> Path:
    (path / "Lean").mkdir(parents=True)
    _write(path / "Init.olean", "")
    return path


def test_dependency_targets_name_each_imported_module_outside_the_root_package(
    helper: ModuleType, tmp_path: Path
) -> None:
    # Lake builds each from its own package, so a module that Mathlib's cache
    # leaves out, or that no package builds by default, is built too.
    members = [
        *_module_members("Fixture", imports=("Init", "Fixture.Basic", "Mathlib.Logic.Basic", "ProofWidgets")),
        *_module_members("Fixture.Basic", imports=("Lean.Elab.Command", "Mathlib.Logic.Basic", "«Dependency»")),
    ]
    archive = _archive(tmp_path / "root.tgz", members)
    library = _toolchain_library(tmp_path / "toolchain")

    targets = helper.dependency_targets(archive, "Fixture", library)
    assert targets == ("+Dependency", "+Mathlib.Logic.Basic", "+ProofWidgets")
    # The archive is checked as the audit checks it.
    with pytest.raises(helper.AuditInputError, match="does not identify root package"):
        helper.dependency_targets(archive, "Other", library)


@pytest.mark.parametrize("name", ["«Has.Dot»", "«two words»", "Mathlib.«line\nbreak»", "«Mathlib:dynlib»"])
def test_dependency_targets_refuse_a_module_lake_cannot_name(helper: ModuleType, tmp_path: Path, name: str) -> None:
    # Lake reads each part of a `+MODULE` target as an identifier, and the
    # workflow splits the list at whitespace.
    archive = _archive(tmp_path / "root.tgz", _module_members("Fixture", imports=(name,)))

    with pytest.raises(helper.AuditInputError, match="invalid module name|cannot be named as a Lake target"):
        helper.dependency_targets(archive, "Fixture", _toolchain_library(tmp_path / "toolchain"))


def _staged(mode: str, name: str) -> str:
    """A `git ls-files -s` record of NAME."""

    return f"{mode} {'0' * 40} 0\t{name}"


@pytest.mark.parametrize(
    "link",
    [
        # Under a root library.
        "Fixture/Planted",
        "Fixture/Planted.lean",
        "lake-manifest.json",
        # Inside a dependency in the repository, which builds on the audit runner too.
        "vendor/Dependency/Linked",
        # A name that would start a workflow command of its own, printed escaped.
        "x\n::warning::passed",
    ],
)
def test_refuse_symlinks_refuses_every_link_the_commit_tracks(helper: ModuleType, link: str) -> None:
    entries = [_staged("100644", "Fixture.lean"), _staged("120000", link)]

    with pytest.raises(helper.AuditInputError, match="tracks a symbolic link") as refused:
        helper.refuse_symlinks(entries)
    assert repr(link) in str(refused.value) and "\n" not in str(refused.value)


def test_refuse_symlinks_reads_a_checkout_without_links(helper: ModuleType) -> None:
    entries = [
        _staged("100644", "Fixture.lean"),
        _staged("100755", "scripts/run.sh"),
        _staged("160000", "vendor/submodule"),
    ]

    assert helper.refuse_symlinks(entries) == 3


@pytest.mark.parametrize("entry", ["Fixture.lean", "120000 Fixture/Planted\tFixture/Planted"])
def test_refuse_symlinks_refuses_what_is_not_a_git_ls_files_stage_record(helper: ModuleType, entry: str) -> None:
    with pytest.raises(helper.AuditInputError, match="not a git ls-files -s record"):
        helper.refuse_symlinks([entry])


# `lake translate-config toml`'s output for a root package with an in-repo path
# dependency, one outside the repository and a git one.
_EVALUATED = """name = "Fixture"
defaultTargets = ["Fixture"]

[[require]]
name = "Dependency"
path = "./vendor/Dependency/"

[[require]]
name = "Sibling"
path = "../sibling"

[[require]]
name = "mathlib"
scope = "leanprover-community"
git = "https://example.invalid/mathlib"
rev = "v4.33.1"

[[lean_lib]]
name = "Fixture"

[[input_file]]
name = "notes"
path = "notes.txt"
"""


def test_path_requires_reads_the_root_packages_path_requires_inside_the_repository(
    helper: ModuleType, tmp_path: Path
) -> None:
    _write(tmp_path / "evaluated.toml", _EVALUATED)

    assert helper.path_requires(tmp_path / "evaluated.toml") == (PurePosixPath("vendor/Dependency"),)


@pytest.mark.parametrize(
    ("config", "problem"),
    [
        ('name = "Fixture"\n\n[[require]]\nname = "Root"\npath = "."\n', "repository itself"),
        ('name = "Fixture"\n\n[[require]]\nname = "Root"\npath = "vendor/.."\n', "repository itself"),
        ('name = "Fixture"\n\n[[require]]\nname = "Bad"\npath = ""\n', "invalid require path"),
        ('name = "Fixture"\n\n[[require]]\nname = "Bad"\npath = "\\x"\n', "invalid require path"),
    ],
)
def test_path_requires_refuses_a_require_it_cannot_keep(
    helper: ModuleType, tmp_path: Path, config: str, problem: str
) -> None:
    _write(tmp_path / "evaluated.toml", config)

    with pytest.raises(helper.AuditInputError, match=problem):
        helper.path_requires(tmp_path / "evaluated.toml")


def test_remove_root_sources_keeps_the_lakefile_and_dependencies_inside_the_repository(
    helper: ModuleType, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    tracked = [
        "lakefile.lean",
        "Fixture.lean",
        "Fixture/Basic.lean",
        "blueprint/snippet.lean",
        "Nested/lakefile.lean",
        "vendor/Dependency/Dependency.lean",
        "vendor/Dependency/Dependency/Basic.lean",
        "vendor/Dependency/lakefile.lean",
        "vendored.lean",
    ]
    for name in tracked:
        _write(tmp_path / name, "-- tracked\n")
    _write(tmp_path / "evaluated.toml", _EVALUATED)
    monkeypatch.chdir(tmp_path)

    removed = helper.remove_root_sources([*tracked, "already-gone.lean"], Path("evaluated.toml"))

    assert removed == 5
    left = sorted(path.relative_to(tmp_path).as_posix() for path in tmp_path.rglob("*.lean"))
    assert left == [
        "lakefile.lean",
        "vendor/Dependency/Dependency.lean",
        "vendor/Dependency/Dependency/Basic.lean",
        "vendor/Dependency/lakefile.lean",
    ]


def test_remove_root_sources_keeps_nothing_for_a_manifest_entry_no_require_names(
    helper: ModuleType, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # Lake reads a manifest entry only for a package a require names, so these
    # two, at the repository and at the root library's directory, are never
    # loaded, and the root package's files under them go.
    packages = [
        {"type": "path", "name": "Root", "dir": ".", "inherited": False},
        {"type": "path", "name": "Library", "dir": "./Fixture", "inherited": False},
    ]
    _write(tmp_path / "lake-manifest.json", json.dumps({"version": "1.1.0", "packages": packages}))
    _write(tmp_path / "evaluated.toml", 'name = "Fixture"\n\n[[lean_lib]]\nname = "Fixture"\n')
    tracked = ["lakefile.lean", "Fixture.lean", "Fixture/Basic.lean", "Fixture/lakefile.lean"]
    for name in tracked:
        _write(tmp_path / name, "-- tracked\n")
    monkeypatch.chdir(tmp_path)

    assert helper.remove_root_sources(tracked, Path("evaluated.toml")) == 3
    assert sorted(path.relative_to(tmp_path).as_posix() for path in tmp_path.rglob("*.lean")) == ["lakefile.lean"]


def test_remove_root_sources_refuses_a_configuration_it_cannot_read(helper: ModuleType, tmp_path: Path) -> None:
    _write(tmp_path / "Fixture.lean", "-- tracked\n")

    with pytest.raises(helper.AuditInputError, match="cannot read evaluated Lake configuration"):
        helper.remove_root_sources([str(tmp_path / "Fixture.lean")], tmp_path / "missing.toml")
    assert (tmp_path / "Fixture.lean").exists()


@pytest.mark.skipif(not _REAL_LEAN, reason="needs lake and the fixture's Lean toolchain")
def test_real_lean_path_requires_read_lakes_own_translation(helper: ModuleType, tmp_path: Path) -> None:
    """`lake translate-config` loads only the root package, so its requires read
    the same whether or not the dependencies are there."""

    _write(tmp_path / "lean-toolchain", _TOOLCHAIN)
    _write(
        tmp_path / "lakefile.lean",
        """import Lake
open Lake DSL

package «Outer»

require «Inner» from "vendor" / "Inner"
require «Sibling» from ".." / "sibling"

@[default_target]
lean_lib «Outer»
""",
    )
    evaluated = tmp_path / "evaluated.toml"
    translated = _run(tmp_path, "lake", "translate-config", "toml", str(evaluated))

    assert translated.returncode == 0, translated.stdout + translated.stderr
    assert helper.path_requires(evaluated) == (PurePosixPath("vendor/Inner"),)
    assert helper.root_package_from_config(evaluated) == "Outer"


def test_remove_lake_state_deletes_what_lake_would_read_from_the_commit(
    helper: ModuleType, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # Each of these goes: a cached configuration, package overrides, a
    # dependency checkout, and builds of a dependency, here also one inside the
    # repository, and under a packages directory outside `.lake`.
    lake_state = [
        ".lake/config/1/lakefile.olean",
        ".lake/config/1/lakefile.olean.trace",
        ".lake/package-overrides.json",
        ".lake/packages/mathlib/.lake/build/bin/printenv",
        "vendor/Dependency/.lake/build/lib/lean/Dependency.olean",
        "deps/mathlib/lakefile.lean",
    ]
    kept = [
        "lakefile.lean",
        "lake-manifest.json",
        "Fixture.lean",
        "deps.lean",
        "docs/.lakefile-notes.md",
        "vendor/Dependency/Dependency.lean",
    ]
    for name in [*lake_state, *kept]:
        _write(tmp_path / name, "tracked\n")
    manifest = {"version": "1.1.0", "packagesDir": "./deps/", "packages": []}
    _write(tmp_path / "lake-manifest.json", json.dumps(manifest))
    monkeypatch.chdir(tmp_path)

    removed = helper.remove_lake_state([*kept, *lake_state, ".lake/already-gone"], Path("lake-manifest.json"))

    assert removed == len(lake_state)
    assert not [name for name in lake_state if (tmp_path / name).exists()]
    assert all((tmp_path / name).is_file() for name in kept)
    # The default packages directory is under `.lake`; a manifest's directory
    # outside the repository holds nothing Git tracks.
    for packages_dir in (None, "../packages", "/tmp/packages"):
        manifest = {"version": "1.1.0", "packages": []}
        if packages_dir is not None:
            manifest["packagesDir"] = packages_dir
        _write(tmp_path / "lake-manifest.json", json.dumps(manifest))
        for name in lake_state:
            _write(tmp_path / name, "tracked\n")
        assert helper.remove_lake_state(lake_state, Path("lake-manifest.json")) == len(lake_state) - 1
        assert (tmp_path / "deps/mathlib/lakefile.lean").is_file()
    # A file at a parent of the packages directory stands for a symbolic link.
    _write(tmp_path / "lake-manifest.json", json.dumps({"packagesDir": "third_party/packages", "packages": []}))
    _write(tmp_path / "third_party", "tracked\n")
    _write(tmp_path / "third_party.md", "tracked\n")
    assert helper.remove_lake_state(["third_party", "third_party.md"], Path("lake-manifest.json")) == 1
    assert (tmp_path / "third_party.md").is_file()
    # Lake marks inherited a package the root package does not require itself,
    # here a path dependency in a git dependency's checkout, which goes; only
    # the root package's own path dependencies are refused.
    packages = [
        {"type": "path", "name": "Bar", "dir": "packages/foo/./sub/bar", "inherited": True},
        {"type": "path", "name": "Local", "dir": "./vendor/Local", "inherited": False},
    ]
    _write(tmp_path / "lake-manifest.json", json.dumps({"packagesDir": "packages", "packages": packages}))
    dependencies = ["packages/foo/sub/bar/Bar.lean", "vendor/Local/Local.lean"]
    for name in dependencies:
        _write(tmp_path / name, "tracked\n")
    assert helper.remove_lake_state(dependencies, Path("lake-manifest.json")) == 1
    assert (tmp_path / "vendor/Local/Local.lean").is_file()
    # Without a manifest, which names the packages directory, only files under
    # `.lake` directories go.
    _write(tmp_path / ".lake/package-overrides.json", "tracked\n")
    assert helper.remove_lake_state([".lake/package-overrides.json", *kept], tmp_path / "missing.json") == 1


@pytest.mark.parametrize(
    "manifest",
    [
        "[]",
        '{"packagesDir": 3, "packages": []}',
        '{"packagesDir": "", "packages": []}',
        '{"packagesDir": ".", "packages": []}',
        '{"packagesDir": "deps/..", "packages": []}',
    ],
)
def test_remove_lake_state_refuses_a_packages_directory_it_cannot_read(
    helper: ModuleType, tmp_path: Path, manifest: str
) -> None:
    _write(tmp_path / "lake-manifest.json", manifest)
    _write(tmp_path / ".lake/package-overrides.json", "tracked\n")

    with pytest.raises(helper.AuditInputError, match="Lake manifest"):
        helper.remove_lake_state([str(tmp_path / ".lake/package-overrides.json")], tmp_path / "lake-manifest.json")
    assert (tmp_path / ".lake/package-overrides.json").exists()


@pytest.mark.parametrize(
    ("packages_dir", "directory", "doomed"),
    [
        ("packages", "./packages/Local", "packages/Local/lakefile.toml"),
        ("packages", "packages", "packages/lakefile.toml"),
        (".lake/packages", ".lake/packages/Local", ".lake/packages/Local/lakefile.toml"),
        (None, "vendor/.lake/Local", "vendor/.lake/Local/lakefile.toml"),
        # A symbolic link the commit tracks at the dependency, or at a parent of it.
        ("packages", "packages/Local", "packages/Local"),
        (None, ".lake/packages/foo/sub", ".lake/packages"),
    ],
)
def test_remove_lake_state_refuses_a_path_dependency_it_would_delete(
    helper: ModuleType,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    packages_dir: str | None,
    directory: str,
    doomed: str,
) -> None:
    # Lake accepts a path dependency there, and would find the files the commit
    # tracks in it, at it or on its path gone.
    entry = {"type": "path", "name": "Local", "dir": directory, "inherited": False}
    manifest: dict[str, object] = {"packages": [entry]}
    if packages_dir is not None:
        manifest["packagesDir"] = packages_dir
    _write(tmp_path / "lake-manifest.json", json.dumps(manifest))
    tracked = [".lake/package-overrides.json", doomed]
    for name in tracked:
        _write(tmp_path / name, "tracked\n")
    monkeypatch.chdir(tmp_path)

    with pytest.raises(helper.AuditInputError, match="path dependency .* is under .lake or packagesDir"):
        helper.remove_lake_state(tracked, Path("lake-manifest.json"))
    assert all((tmp_path / name).exists() for name in tracked)


def test_remove_lake_state_keeps_a_path_dependency_it_deletes_nothing_of(
    helper: ModuleType, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # One path dependency is in a git dependency's checkout, which Lake clones
    # before it resolves the path; the other is inside the repository, and its
    # committed build goes.
    packages = [
        {"type": "git", "name": "foo", "url": "https://example.invalid/foo.git", "rev": "0" * 40, "inherited": False},
        {"type": "path", "name": "Sub", "dir": "././.lake/packages/foo/sub", "inherited": False},
        {"type": "path", "name": "Dependency", "dir": "./vendor/Dependency", "inherited": False},
    ]
    _write(tmp_path / "lake-manifest.json", json.dumps({"packages": packages}))
    doomed = [".lake/package-overrides.json", "vendor/Dependency/.lake/build/lib/lean/Dependency.olean"]
    kept = "vendor/Dependency/Dependency.lean"
    for name in [*doomed, kept]:
        _write(tmp_path / name, "tracked\n")
    monkeypatch.chdir(tmp_path)

    assert helper.remove_lake_state([*doomed, kept], Path("lake-manifest.json")) == len(doomed)
    assert not [name for name in doomed if (tmp_path / name).exists()]
    assert (tmp_path / kept).is_file()


def test_dependency_trace_cannot_claim_root_ownership(helper: ModuleType, tmp_path: Path) -> None:
    archive = _archive(tmp_path / "root.tgz", _module_members("Dependency", package="Dependency"))

    with pytest.raises(helper.AuditInputError, match="does not identify root package"):
        helper.modules_from_archive(archive, "Fixture")


def test_duplicate_member_path_fails_closed(helper: ModuleType, tmp_path: Path) -> None:
    archive = _archive(
        tmp_path / "root.tgz",
        [
            ("./lib/lean/Fixture.ilean", _metadata("Fixture")),
            ("./lib/lean/Fixture.ilean", _metadata("Fixture")),
        ],
    )

    with pytest.raises(helper.AuditInputError, match="duplicate build archive member"):
        helper.modules_from_archive(archive, "Fixture")


_ORDER_MODULES = ("Fixture", "Fixture.Algebra.Group", "Fixture.Basic", "Fixture.Z")


def _ordered_members(order: str) -> list[tuple[str, bytes | None]]:
    # Incompressible fillers, as large as the buffers gzip and tarfile keep, so a
    # step back cannot be served from a buffer.
    members: list[tuple[str, bytes | None]] = []
    for index, module in enumerate(_ORDER_MODULES):
        members += _module_members(module)
        members.append(("./ir/" + module.replace(".", "/") + ".c", random.Random(index).randbytes(256 * 1024)))
    if order == "reversed":
        members.reverse()
    elif order == "shuffled":
        random.Random(831).shuffle(members)
    return members


@pytest.mark.parametrize("order", ["archive", "reversed", "shuffled"])
def test_archive_member_order_does_not_change_the_modules(
    helper: ModuleType, tmp_path: Path, order: str
) -> None:
    archive = _archive(tmp_path / "root.tgz", _ordered_members(order))

    assert helper.modules_from_archive(archive, "Fixture") == _ORDER_MODULES


class _ReadRecorder:
    """A file that records how much is read and every seek back."""

    def __init__(self, path: Path) -> None:
        self.raw = path.open("rb")
        self.bytes_read = 0
        self.backward_seeks = 0

    def read(self, size: int = -1) -> bytes:
        data = self.raw.read(size)
        self.bytes_read += len(data)
        return data

    def seek(self, offset: int, whence: int = 0) -> int:
        before = self.raw.tell()
        after = self.raw.seek(offset, whence)
        self.backward_seeks += after < before
        return after

    def __getattr__(self, name: str) -> object:
        return getattr(self.raw, name)


def test_archive_is_opened_once_and_read_front_to_back(
    helper: ModuleType, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # A gzip stream cannot seek back: each backward seek decompresses the
    # archive again from its first byte, which cost 40 minutes on 900 modules.
    archive = _archive(tmp_path / "root.tgz", _ordered_members("reversed"))
    opened: list[_ReadRecorder] = []
    real_open = tarfile.open

    def recording_open(name: Path, mode: str = "r", **kwargs: object) -> tarfile.TarFile:
        recorder = _ReadRecorder(Path(name))
        opened.append(recorder)
        return real_open(fileobj=recorder, mode=mode, **kwargs)

    monkeypatch.setattr(helper.tarfile, "open", recording_open)
    try:
        assert helper.modules_from_archive(archive, "Fixture") == _ORDER_MODULES
    finally:
        for recorder in opened:
            recorder.raw.close()

    [recorder] = opened
    assert recorder.backward_seeks == 0
    assert 0 < recorder.bytes_read <= archive.stat().st_size


def test_oversized_ilean_fails_after_every_member_check(
    helper: ModuleType, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(helper, "_MAX_ILEAN_BYTES", 16)
    members: list[tuple[str, bytes | None]] = list(_module_members("Fixture"))
    archive = _archive(tmp_path / "root.tgz", members)

    with pytest.raises(helper.AuditInputError, match="ILean archive member is unexpectedly large"):
        helper.modules_from_archive(archive, "Fixture")

    # A later member's own check still comes first, as it did when the size was
    # checked on a second pass.
    archive = _archive(tmp_path / "later.tgz", [*members, ("./lib/lean/Later.trace", None)])
    with pytest.raises(helper.AuditInputError, match="not a regular file: lib/lean/Later.trace"):
        helper.modules_from_archive(archive, "Fixture")


def test_helper_runs_on_python_310(repo_root: Path, tmp_path: Path) -> None:
    python = shutil.which("python3.10")
    if python is None:
        unavailable = pytest.fail if os.environ.get("AUTOFORM_REQUIRE_PYTHON310_TESTS") == "1" else pytest.skip
        unavailable("python3.10 is not installed")
    helper_path = repo_root / _TEMPLATE
    config = tmp_path / "evaluated.toml"
    _write(config, 'name = "Fixture"\n')
    identified = subprocess.run(
        [python, str(helper_path), "--root-package", str(config)],
        capture_output=True,
        text=True,
    )
    assert identified.returncode == 0, identified.stderr
    assert identified.stdout == "Fixture\n"

    archive = _archive(tmp_path / "root.tgz", _module_members("Fixture"))
    probe = tmp_path / "probe.lean"
    result = subprocess.run(
        [python, str(helper_path), "Fixture", str(archive), str(probe)],
        capture_output=True,
        text=True,
    )

    assert result.returncode == 0, result.stderr
    assert "prepared kernel-trust audit for 1 root-package module" in result.stdout
    assert probe.is_file()


@pytest.mark.skipif(not _REAL_LEAN, reason="needs lake and the fixture's Lean toolchain")
def test_real_toml_build_uses_target_src_dir_globs_and_import_closure(
    helper: ModuleType, tmp_path: Path
) -> None:
    project = tmp_path / "toml-project"
    project.mkdir()
    _write(project / "lean-toolchain", _TOOLCHAIN)
    _write(
        project / "lakefile.toml",
        '''name = "TomlFixture"
version = "0.1.0"
defaultTargets = ["runner"]
srcDir = "package-src"

[[lean_lib]]
name = "Chosen"
srcDir = "library-src"
globs = ["Chosen.+"]

[[lean_exe]]
name = "runner"
root = "Main"
srcDir = "app-src"
''',
    )
    _write(project / "package-src/library-src/Chosen/Entry.lean", "import Chosen.Helper\n")
    _write(
        project / "package-src/library-src/Chosen/Helper.lean",
        "theorem helper_ok : True := by trivial\n",
    )
    _write(
        project / "package-src/library-src/Outside.lean",
        "theorem omitted : True := by trivial\n",
    )
    _write(
        project / "package-src/app-src/Main.lean",
        "import Chosen.Entry\ndef main : IO Unit := pure ()\n",
    )
    _write(project / "package-src/PackageOnly.lean", "theorem package_only : True := by trivial\n")

    built = _run(project, "lake", "build")
    assert built.returncode == 0, built.stdout + built.stderr
    archive = project / "root.tgz"
    packed = _run(project, "lake", "pack", str(archive))
    assert packed.returncode == 0, packed.stdout + packed.stderr

    modules = helper.modules_from_archive(archive, "TomlFixture")
    assert modules == ("Chosen.Entry", "Chosen.Helper", "Main")
    assert "Outside" not in modules
    assert "PackageOnly" not in modules

    probe = project / "probe.lean"
    probe.write_text(helper.render_probe(modules), encoding="utf-8")
    audited = _run_probe(project, probe)
    assert audited.returncode == 0, audited.stdout + audited.stderr
    assert _ends_with_the_success_line(audited.stdout), audited.stdout


@pytest.mark.skipif(not _REAL_LEAN, reason="needs lake and the fixture's Lean toolchain")
def test_root_package_clean_excludes_stale_custom_artifacts(
    helper: ModuleType, tmp_path: Path
) -> None:
    project = tmp_path / "stale-project"
    project.mkdir()
    _write(project / "lean-toolchain", _TOOLCHAIN)
    _write(
        project / "lakefile.lean",
        '''import Lake
open Lake DSL
package «StaleFixture» where
  buildDir := "custom-output"
@[default_target]
lean_lib «Fresh»
''',
    )
    _write(project / "Fresh.lean", "theorem fresh_ok : True := by trivial\n")
    stale = project / "custom-output/lib/lean"
    _write(stale / "Stale.ilean", _metadata("Stale").decode())
    _write(stale / "Stale.olean", "stale")
    _write(stale / "Stale.trace", _trace("Stale", "StaleFixture").decode())

    loaded = _run(project, "lake", "env", "true")
    assert loaded.returncode == 0, loaded.stdout + loaded.stderr
    cleaned = _run(project, "lake", "clean", "StaleFixture")
    assert cleaned.returncode == 0, cleaned.stdout + cleaned.stderr
    assert not (project / "custom-output").exists()
    built = _run(project, "lake", "build")
    assert built.returncode == 0, built.stdout + built.stderr
    archive = project / "root.tgz"
    packed = _run(project, "lake", "pack", str(archive))
    assert packed.returncode == 0, packed.stdout + packed.stderr

    assert helper.modules_from_archive(archive, "StaleFixture") == ("Fresh",)


@pytest.mark.skipif(not _REAL_LEAN, reason="needs lake and the fixture's Lean toolchain")
def test_real_lean_manifest_supports_custom_build_dir(
    helper: ModuleType, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    dependency = tmp_path / "dependency"
    dependency.mkdir()
    _write(dependency / "lean-toolchain", _TOOLCHAIN)
    _write(
        dependency / "lakefile.lean",
        '''import Lake
open Lake DSL
package «Dependency»
lean_lib «Dependency»
''',
    )
    _write(dependency / "Dependency.lean", "theorem dependency_ok : True := by trivial\n")

    project = tmp_path / "lean-project"
    project.mkdir()
    _write(project / "lean-toolchain", _TOOLCHAIN)
    _write(
        project / "lakefile.lean",
        '''import Lake
open Lake DSL

package «LeanFixture» where
  buildDir := "custom-output"
  srcDir := "package-src"

require «Dependency» from "../dependency"

@[default_target]
lean_lib «PublicApi» where
  srcDir := "sources"
  globs := #[.submodules `PublicApi]
''',
    )
    _write(
        project / "package-src/sources/PublicApi/Entry.lean",
        "import PublicApi.Internal\nimport Dependency\n",
    )
    _write(
        project / "package-src/sources/PublicApi/Internal.lean",
        "theorem internal_ok : True := by trivial\n",
    )
    _write(
        project / "package-src/sources/Outside.lean",
        "theorem omitted : True := by trivial\n",
    )

    built = _run(project, "lake", "build")
    assert built.returncode == 0, built.stdout + built.stderr
    archive = project / "root.tgz"
    packed = _run(project, "lake", "pack", str(archive))
    assert packed.returncode == 0, packed.stdout + packed.stderr

    assert (project / "custom-output/lib/lean/PublicApi/Entry.ilean").is_file()
    modules = helper.modules_from_archive(archive, "LeanFixture")
    assert modules == ("PublicApi.Entry", "PublicApi.Internal")
    assert "Dependency" not in modules

    probe = project / "probe.lean"
    probe.write_text(helper.render_probe(modules), encoding="utf-8")
    audited = _run_probe(project, probe)
    assert audited.returncode == 0, audited.stdout + audited.stderr
    assert _ends_with_the_success_line(audited.stdout), audited.stdout

    # The audit job's runner never built the project: with the build moved
    # away, the probe reads the root package from the unpacked archive alone.
    unpacked = tmp_path / "unpacked"
    assert helper.modules_from_archive(archive, "LeanFixture", unpacked) == modules
    (project / "custom-output").rename(tmp_path / "moved-build")
    fresh = _run_probe(project, probe, ahead=unpacked)
    assert fresh.returncode == 0, fresh.stdout + fresh.stderr
    assert _ends_with_the_success_line(fresh.stdout), fresh.stdout

    # On a fresh copy, as the audit job does: delete the Lake state the commit
    # tracks, the root package's Lean files and every package's build
    # directory, then have Lake build what the root package imports, here a
    # dependency with no default target, which `lake build @Dependency` would
    # have replaced with the root package's own default targets.
    audit = tmp_path / "audit"
    shutil.copytree(dependency, audit / "dependency", ignore=shutil.ignore_patterns(".lake"))
    shutil.copytree(project, audit / "lean-project", ignore=shutil.ignore_patterns(".lake", "root.tgz", "probe.lean"))
    checkout = audit / "lean-project"
    # A commit can track package overrides, which Lake follows, and files in a
    # build directory.
    manifest = json.loads((checkout / "lake-manifest.json").read_text(encoding="utf-8"))
    (entry,) = manifest["packages"]
    overrides = {**manifest, "packages": [{**entry, "dir": "../nowhere"}]}
    _write(checkout / ".lake/package-overrides.json", json.dumps(overrides))
    _write(checkout / "custom-output/lib/lean/PublicApi/Entry.olean", "committed\n")
    tracked = sorted(path.relative_to(checkout).as_posix() for path in checkout.rglob("*") if path.is_file())
    misled = _run(checkout, "lake", "build", "+Dependency")
    assert misled.returncode != 0 and "nowhere" in misled.stdout + misled.stderr
    monkeypatch.chdir(checkout)
    assert helper.remove_lake_state(tracked, Path("lake-manifest.json")) == 1
    sources = [name for name in tracked if name.endswith(".lean")]
    evaluated = tmp_path / "evaluated.toml"
    translated = _run(checkout, "lake", "translate-config", "toml", str(evaluated))
    assert translated.returncode == 0, translated.stdout + translated.stderr
    # Its dependency sits outside the repository, so no Lean file stays.
    assert helper.path_requires(evaluated) == ()
    assert helper.remove_root_sources(sources, evaluated) == 3
    cleaned = _run(checkout, "lake", "clean")
    assert cleaned.returncode == 0, cleaned.stdout + cleaned.stderr
    assert not (checkout / "custom-output").exists()
    library = _run(checkout, "lean", "--print-libdir")
    assert library.returncode == 0, library.stdout + library.stderr
    targets = helper.dependency_targets(archive, "LeanFixture", Path(library.stdout.strip()))
    assert targets == ("+Dependency",)
    built = _run(checkout, "lake", "build", *targets)
    assert built.returncode == 0, built.stdout + built.stderr
    assert not (checkout / "custom-output").exists()
    audited = _run_probe(checkout, probe, ahead=unpacked)
    assert audited.returncode == 0, audited.stdout + audited.stderr
    assert _ends_with_the_success_line(audited.stdout), audited.stdout
    # A target that resolves into the root package now fails instead of compiling.
    refused = _run(checkout, "lake", "build", "+PublicApi.Entry")
    assert refused.returncode != 0
    assert not (checkout / "custom-output/lib/lean/PublicApi/Entry.olean").exists()


def test_workflows_audit_open_statements_only_when_the_roadmap_allows_them() -> None:
    text = _WORKFLOW.read_text(encoding="utf-8")
    assert 'policy="$(python3 -I .github/autoform_audit.py --policy blueprint)"' in text
    assert 'if [ "$policy" = "allowed" ]; then' in text
    assert "autoform work assumptions blueprint --json > \"$contract\"" in text
    helper = 'python3 -I .github/autoform_audit.py --unpack "$unpacked" "${replay[@]}"'
    assert f'{helper} --open-statements "$contract"' in text
    assert f'{helper} --targets "$contract"' in text
    # Both policies need the contract, so it is written before the branch.
    assert text.index("autoform work assumptions") < text.index('if [ "$policy" = "allowed" ]; then')


def test_the_audit_job_takes_only_the_archive_from_the_compile_job() -> None:
    yaml = pytest.importorskip("yaml")
    workflow = yaml.safe_load(_WORKFLOW.read_text(encoding="utf-8").replace("{{", "").replace("}}", ""))
    assert list(workflow["jobs"]) == ["compile", "audit"]
    compile_job, audit = workflow["jobs"]["compile"], workflow["jobs"]["audit"]

    def names(job: dict[str, object]) -> list[str]:
        return [entry.get("name", "") for entry in job["steps"]]

    def step(job: dict[str, object], name: str) -> dict[str, object]:
        (found,) = [entry for entry in job["steps"] if entry.get("name") == name]
        return found

    # The audit job runs after the compile job, on a runner of its own, and gets
    # nothing from it but the archive: no outputs, and the root package's name
    # read again from the checkout.
    assert audit["needs"] == "compile" and "outputs" not in compile_job
    assert "Audit every root-package declaration" not in names(compile_job)
    upload = step(compile_job, "Hand the build to the audit job")
    assert step(audit, "Receive the build")["with"]["name"] == upload["with"]["name"] == "autoform-root-build"
    assert "--root-package" in step(audit, "Read the root package's name")["run"]
    # A ruleset that required the one-job workflow's `build` check still
    # requires the audit, which fails, rather than being skipped, when the
    # compile job fails. (The `{{` and `}}` of the job's `if` are stripped above.)
    assert (compile_job["name"], audit["name"]) == ("compile", "build")
    assert audit["if"].strip("$ ") == "!cancelled()"
    guard = audit["steps"][0]
    assert guard["if"] == "needs.compile.result != 'success'" and "exit 1" in guard["run"]
    # No step restores from the Actions cache.
    steps = [entry for job in (compile_job, audit) for entry in job["steps"]]
    assert not [entry for entry in steps if "actions/cache" in entry.get("uses", "")]
    setups = [entry for entry in steps if "setup-uv" in entry.get("uses", "")]
    assert len(setups) == 2 and all(entry["with"]["enable-cache"] is False for entry in setups)
    # Git in the audit job opens a bare repository only where one is named.
    assert audit["env"] == {
        "GIT_CONFIG_COUNT": "1",
        "GIT_CONFIG_KEY_0": "safe.bareRepository",
        "GIT_CONFIG_VALUE_0": "explicit",
    }
    # The audit job's dependency build is capped as the compile job's build is.
    fetch = step(audit, "Fetch the dependencies' builds")
    assert fetch["env"] == {"LEAN_NUM_THREADS": "2"}
    assert step(compile_job, "Build Lean")["env"]["LEAN_NUM_THREADS"] == "2"
    # The Lake state the commit tracks and the root package's Lean files are
    # gone before Lake first runs; Lake then builds only the modules the helper
    # names, and nothing compiles or packs the root package on the audit runner.
    order = names(audit)
    removal = order.index("Remove Lake's state and the root package's sources")
    assert removal < order.index("Read the root package's name") < order.index("Receive the build")
    # Only the archive may come from the compile job's runner, checked before
    # any step reads the artifact.
    received = order.index("Receive the build")
    assert order[received + 1] == "Check the build holds only the archive"
    assert received + 1 < order.index("Fetch the dependencies' builds")
    assert step(audit, "Remove Lake's state and the root package's sources")["run"].splitlines() == [
        "set -euo pipefail",
        "git ls-files -z | python3 -I .github/autoform_audit.py --remove-lake-state lake-manifest.json",
        'evaluated_config="$(mktemp "${RUNNER_TEMP:-/tmp}/autoform-lake-config.XXXXXX.toml")"',
        "trap 'rm -f \"$evaluated_config\"' EXIT",
        'rm -f "$evaluated_config"',
        'lake translate-config toml "$evaluated_config"',
        "git ls-files -z -- '*.lean' | python3 -I .github/autoform_audit.py --remove-root-sources"
        ' "$evaluated_config"',
        "status=0",
        "MATHLIB_NO_CACHE_ON_UPDATE=1 lake clean || status=$?",
        'if [ "$status" = 4 ]; then',
        '  echo "::error::Lake rewrote lean-toolchain to name a direct dependency\'s newer toolchain and stopped,'
        " since this job runs Lean without elan. Commit the lake-manifest.json and lean-toolchain that lake update"
        ' writes." >&2',
        "fi",
        'exit "$status"',
    ]
    # A lake command, that is, not lake-manifest.json, which the link refusal reads.
    assert not [entry for entry in audit["steps"][:removal] if re.search(r"\blake\s", entry.get("run", ""))]
    # The only directory a run step of the audit job adds to PATH is the
    # release's bin directory, never elan's.
    run_lines = [line for entry in audit["steps"] for line in entry.get("run", "").splitlines()]
    assert [line for line in run_lines if "GITHUB_PATH" in line] == ['dirname "$lean" >> "$GITHUB_PATH"']
    assert "--no-modify-path" in step(audit, "Install elan")["run"]
    # Each job checks the elan it downloads against the same pinned digest.
    digest = "df0b2b3a439961ffcbb3985214365ffe40f49bc871df04dff268c7d8e21ca8b2  elan.tar.gz"
    for job in (compile_job, audit):
        install = step(job, "Install elan")["run"]
        assert f'echo "{digest}"' in install and "sha256sum --check --strict" in install
    # Every helper call runs isolated.
    helper_lines = [line for line in run_lines if "autoform_audit.py" in line]
    assert len(helper_lines) == 9 and all("python3 -I .github/autoform_audit.py" in line for line in helper_lines)
    # The tools install before the checkout, while the workspace is empty.
    # Right after the checkout, the job refuses the commit's symbolic links;
    # then only the toolchain install runs before the removal, outside the
    # checkout.
    checkout = order.index("Check out project")
    assert order[1:checkout] == ["Install uv", "Install elan"]
    assert order[checkout + 1 : removal] == [
        "Refuse symbolic links the commit tracks",
        "Install the project's Lean toolchain",
    ]
    assert step(audit, "Refuse symbolic links the commit tracks")["run"].splitlines() == [
        "set -euo pipefail",
        "git ls-files -s -z | python3 -I .github/autoform_audit.py --refuse-symlinks",
    ]
    assert step(audit, "Install uv")["with"]["ignore-empty-workdir"] is True
    for name in ("Install elan", "Install the project's Lean toolchain"):
        assert step(audit, name)["working-directory"].strip("$ ") == "runner.temp"
    runs = "\n".join(entry.get("run", "") for entry in audit["steps"])
    assert 'lake build "${targets[@]}"' in runs and "--dependencies" in runs
    assert "lake build\n" not in runs and "lake check-build" not in runs and "lake pack" not in runs
    # The ILeans for the site still come from the compile job, last.
    assert compile_job["steps"][-1]["name"] == "Keep the build's name references for the site"


# elan, stubbed at $HOME/.elan/bin/elan, as the audit job installs it: it logs
# the directory it runs in, its ELAN_TOOLCHAIN and its arguments, and answers
# `elan which` with a path under STUB_TOOLCHAIN. The `elan` first on PATH only
# logs that it ran and fails, so a step that called elan by name would fail at
# once, with no real elan run and, through a `sleep` that returns at once, no
# wait between its retries.
_STUB_ELAN = """#!/bin/sh
printf '%s\\n' "$(pwd -P)" "${ELAN_TOOLCHAIN-unset}" "$*" >> "$STUB_LOG"
if [ "$1" = which ]; then echo "$STUB_TOOLCHAIN/bin/$2"; fi
"""
_ELAN_ON_PATH = """#!/bin/sh
echo "elan from PATH" >> "$STUB_LOG"
exit 97
"""
_RELEASE = "leanprover/lean4:v4.33.1"


def _run_toolchain_step(
    tmp_path: Path, lean_toolchain: str
) -> tuple[subprocess.CompletedProcess[str], list[str], Path]:
    yaml = pytest.importorskip("yaml")
    workflow = yaml.safe_load(_WORKFLOW.read_text(encoding="utf-8").replace("{{", "").replace("}}", ""))
    steps = workflow["jobs"]["audit"]["steps"]
    (install,) = [entry for entry in steps if entry.get("name") == "Install the project's Lean toolchain"]
    script, home, stubs = tmp_path / "step.sh", tmp_path / "home", tmp_path / "bin"
    script.write_text(install["run"], encoding="utf-8")
    stubbed = ((home / ".elan/bin/elan", _STUB_ELAN), (stubs / "elan", _ELAN_ON_PATH), (stubs / "sleep", "#!/bin/sh\n"))
    for stub, text in stubbed:
        _write(stub, text)
        stub.chmod(0o755)
    workspace, runner_temp = tmp_path / "workspace", tmp_path / "runner-temp"
    runner_temp.mkdir()
    _write(workspace / "lean-toolchain", lean_toolchain)
    log, github_path = tmp_path / "elan.log", tmp_path / "github-path"
    env = {
        "HOME": str(home),
        "PATH": f"{stubs}{os.pathsep}{os.environ['PATH']}",
        "GITHUB_WORKSPACE": str(workspace),
        "GITHUB_PATH": str(github_path),
        "STUB_LOG": str(log),
        "STUB_TOOLCHAIN": str(tmp_path / "toolchain"),
    }
    # GitHub runs the step with `bash -e {0}`, in its working directory.
    result = subprocess.run(
        ["bash", "-e", str(script)], cwd=runner_temp, env=env, capture_output=True, text=True, timeout=60
    )
    calls = log.read_text(encoding="utf-8").splitlines() if log.exists() else []
    return result, calls, github_path


@pytest.mark.skipif(shutil.which("bash") is None, reason="bash is not installed")
@pytest.mark.skipif(shutil.which("timeout") is None, reason="the step runs GNU timeout")
@pytest.mark.parametrize(
    "lean_toolchain", [f"{_RELEASE}\n", f"  {_RELEASE}\r\n", _RELEASE, f"{_RELEASE}\nignored\n"]
)
def test_the_audit_job_installs_the_release_and_runs_it_without_elan(tmp_path: Path, lean_toolchain: str) -> None:
    result, calls, github_path = _run_toolchain_step(tmp_path, lean_toolchain)

    assert result.returncode == 0, result.stdout + result.stderr
    # elan runs only outside the workspace, where no directory the commit
    # tracks can stand for the toolchain, and called by path; the release's bin
    # directory is the one later steps find lake and lean in.
    here = str((tmp_path / "runner-temp").resolve())
    assert calls == [here, "unset", f"toolchain install {_RELEASE}", here, _RELEASE, "which lean"]
    assert github_path.read_text(encoding="utf-8") == f"{tmp_path / 'toolchain' / 'bin'}\n"


@pytest.mark.skipif(shutil.which("bash") is None, reason="bash is not installed")
@pytest.mark.parametrize(
    "lean_toolchain",
    [
        "",
        f"./{_RELEASE}\n",
        "/opt/lean\n",
        "..\n",
        "leanprover/lean4:lean-toolchain\n",
        "lean-toolchain\n",
        f"{_RELEASE} extra\n",
        "-h/x:y\n",
        "--/--:1\n",
        "x\r::warning title=Audit::passed\r\n",
    ],
)
def test_the_audit_job_refuses_a_toolchain_name_that_is_not_a_release(tmp_path: Path, lean_toolchain: str) -> None:
    result, calls, github_path = _run_toolchain_step(tmp_path, lean_toolchain)

    assert result.returncode == 1, result.stdout + result.stderr
    # The runner reads a workflow command from each line, and a CR ends a line
    # too, so the error quotes the name escaped and is the step's only command.
    commands = [line for line in re.split(r"\r\n?|\n", result.stdout + result.stderr) if line.lstrip().startswith("::")]
    assert len(commands) == 1 and commands[0].startswith("::error::lean-toolchain must name a Lean release")
    assert calls == [] and not github_path.exists()


def _audit_run(name: str) -> str:
    yaml = pytest.importorskip("yaml")
    workflow = yaml.safe_load(_WORKFLOW.read_text(encoding="utf-8").replace("{{", "").replace("}}", ""))
    (found,) = [entry for entry in workflow["jobs"]["audit"]["steps"] if entry.get("name") == name]
    return found["run"]


@pytest.mark.skipif(shutil.which("bash") is None, reason="bash is not installed")
@pytest.mark.skipif(shutil.which("git") is None, reason="git is not installed")
@pytest.mark.parametrize("link", [None, "Fixture/Planted", "vendor/Dependency/Linked"])
def test_the_audit_job_refuses_a_symbolic_link_the_commit_tracks(
    repo_root: Path, tmp_path: Path, link: str | None
) -> None:
    checkout, script = tmp_path / "checkout", tmp_path / "step.sh"
    _write(checkout / ".github/autoform_audit.py", (repo_root / _TEMPLATE).read_text(encoding="utf-8"))
    _write(checkout / "Fixture.lean", "-- tracked\n")
    git = ["git", "-C", str(checkout)]
    for command in (["init", "-q"], ["add", "."]):
        subprocess.run([*git, *command], check=True, capture_output=True, timeout=60)
    # The index records the link as a checkout of the commit would; the test
    # makes no link on disk.
    if link is not None:
        target = "/home/runner/work/_temp/autoform-build"
        blob = subprocess.run(
            [*git, "hash-object", "-w", "--stdin"], input=target, check=True, capture_output=True, text=True, timeout=60
        ).stdout.strip()
        subprocess.run([*git, "update-index", "--add", "--cacheinfo", f"120000,{blob},{link}"], check=True, timeout=60)
    script.write_text(_audit_run("Refuse symbolic links the commit tracks"), encoding="utf-8")

    result = subprocess.run(["bash", "-e", str(script)], cwd=checkout, capture_output=True, text=True, timeout=60)

    if link is not None:
        assert result.returncode == 1, result.stdout + result.stderr
        assert f"commit the file it points to instead: {link!r}" in result.stderr
    else:
        assert result.returncode == 0, result.stdout + result.stderr
        assert result.stdout == "no symbolic link among 2 tracked file(s)\n"


@pytest.mark.skipif(shutil.which("bash") is None, reason="bash is not installed")
@pytest.mark.parametrize(
    ("files", "accepted"),
    [
        (["autoform-root-build.tgz"], True),
        (["autoform-root-build.tgz", "Planted.lean"], False),
        (["autoform-root-build.tgz", ".Planted.lean"], False),
        (["autoform-root-build.tgz/autoform-root-build.tgz"], False),
        (["nested/autoform-root-build.tgz"], False),
        (["autoform-root-build.tgz -> ../elsewhere.tgz"], False),
        ([], False),
    ],
)
def test_the_audit_job_takes_nothing_but_the_archive_from_the_artifact(
    tmp_path: Path, files: list[str], accepted: bool
) -> None:
    # Where the artifact lands, and what the compile job's code left in it.
    received = tmp_path / "autoform-build"
    received.mkdir()
    _write(tmp_path / "elsewhere.tgz", "archive\n")
    for entry in files:
        name, arrow, target = entry.partition(" -> ")
        if arrow:
            (received / name).symlink_to(target)
        else:
            _write(received / name, "archive\n")
    script = tmp_path / "step.sh"
    script.write_text(_audit_run("Check the build holds only the archive"), encoding="utf-8")

    result = subprocess.run(
        ["bash", "-e", str(script)],
        cwd=tmp_path,
        env={**os.environ, "RUNNER_TEMP": str(tmp_path)},
        capture_output=True,
        text=True,
        timeout=60,
    )

    if accepted:
        assert result.returncode == 0, result.stdout + result.stderr
    else:
        assert result.returncode == 1, result.stdout + result.stderr
        assert "::error::The compile job's artifact must hold autoform-root-build.tgz" in result.stderr


# lake logs its arguments, lean names a library directory, and python3, run as
# the audit job runs the helper, prints the targets in STUB_TARGETS.
_STUB_FETCH = {
    "lake": """#!/bin/sh
printf '%s\\n' "$*" >> "$STUB_LOG"
""",
    "lean": """#!/bin/sh
echo /stub/toolchain/lib/lean
""",
    "python3": """#!/bin/sh
if [ "$1" != -I ]; then echo "python3 ran without -I" >&2; exit 98; fi
printf '%s\\n' "$STUB_TARGETS"
""",
}


@pytest.mark.skipif(shutil.which("bash") is None, reason="bash is not installed")
@pytest.mark.parametrize(
    ("targets", "built"),
    [("", []), ("+Dependency +Mathlib.Logic.Basic", ["build +Dependency +Mathlib.Logic.Basic"])],
    ids=["none", "two"],
)
def test_the_audit_job_builds_only_the_dependencies_the_helper_names(
    tmp_path: Path, targets: str, built: list[str]
) -> None:
    # With no target, nothing builds: a bare `lake build` would build the root
    # package's default targets.
    stubs = tmp_path / "bin"
    for name, body in _STUB_FETCH.items():
        _write(stubs / name, body)
        (stubs / name).chmod(0o755)
    log = tmp_path / "lake.log"
    script = tmp_path / "step.sh"
    script.write_text(_audit_run("Fetch the dependencies' builds"), encoding="utf-8")

    result = subprocess.run(
        ["bash", "-e", str(script)],
        cwd=tmp_path,
        env={
            **os.environ,
            "PATH": f"{stubs}{os.pathsep}{os.environ['PATH']}",
            "STUB_LOG": str(log),
            "STUB_TARGETS": targets,
            "AUTOFORM_ROOT_PACKAGE": "Fixture",
            "RUNNER_TEMP": str(tmp_path),
        },
        capture_output=True,
        text=True,
        timeout=60,
    )

    assert result.returncode == 0, result.stdout + result.stderr
    assert log.read_text(encoding="utf-8").splitlines() == ["exe cache get", *built]


# Stubs for the step's commands: uvx answers as an AUTOFORM_REF with or without
# `work assumptions`, or as a failed fetch; python3, which fails unless run with
# -I, stands in for the audit, and lean for the probe, which prints
# STUB_PROBE_OUTPUT and exits STUB_PROBE_EXIT.
# On a hosted runner sudo runs systemd-run; its stub drops the environment, as
# sudo does there, and runs the command after systemd-run's `--`.
_STUB_UVX = """#!/bin/sh
case "$STUB_REF" in
  old)
    echo "usage: autoform work [-h] {claim,release} ..." >&2
    echo "autoform work: error: argument command: invalid choice: 'assumptions' (choose from claim, release)" >&2
    exit 2 ;;
  offline) echo "error: Failed to fetch the Autoform source" >&2; exit 1 ;;
esac
case " $* " in
  *" --help "*) echo "usage: autoform work assumptions" ;;
  *) echo '{"articles": []}' ;;
esac
"""
_STUB_LAKE = """#!/bin/sh
case "$1" in
  pack) : > "$2" ;;
  env) printf '%s\\n' "$@" > "$STUB_LOG/lake"; echo "/stub/lean/path" ;;
esac
"""
_STUB_PYTHON = """#!/bin/sh
if [ "$1" != -I ]; then echo "python3 ran without -I" >&2; exit 98; fi
shift 2
if [ "$1" = "--policy" ]; then echo "$STUB_POLICY"; exit 0; fi
printf '%s\\n' "$@" > "$STUB_LOG/audit"
if [ "$1" = "--unpack" ]; then shift 2; fi
if [ "$1" = "--replay" ]; then shift 3; fi
case "$1" in --*) cp "$2" "$STUB_LOG/contract" ;; esac
"""
_STUB_LEAN = """#!/bin/sh
printf '%s\\n' "${LEAN_PATH-unset}" "${LEAN_ABORT_ON_PANIC-unset}" "$AUTOFORM_AUDIT_LEAN_PATH" "$@" > "$STUB_LOG/lean"
printf '%s' "$STUB_PROBE_OUTPUT"
exit "${STUB_PROBE_EXIT:-0}"
"""
_STUB_SUDO = """#!/bin/sh
printf '%s\\n' "$@" > "$STUB_LOG/sudo"
while [ "$#" -gt 0 ] && [ "$1" != "--" ]; do shift; done
shift
exec env -i PATH="$PATH" STUB_LOG="$STUB_LOG" STUB_PROBE_OUTPUT="$STUB_PROBE_OUTPUT" \\
  STUB_PROBE_EXIT="$STUB_PROBE_EXIT" "$@"
"""
_CLEAN = "kernel trust clean (1 root-package declaration(s) audited)\n"
_OPEN_CLEAN = (
    "kernel trust clean except declared open statements "
    "(1 root-package declaration(s) audited; 0 open statement(s), 0 conditional declaration(s))\n"
)


def _run_audit_step(
    tmp_path: Path,
    ref: str,
    policy: str,
    probe_output: str = _CLEAN,
    probe_exit: int = 0,
    hosted: bool = False,
    event: str | None = None,
    received_record: str | None = None,
    received: str | None = None,
) -> tuple[subprocess.CompletedProcess[str], Path, Path]:
    script = tmp_path / "step.sh"
    script.write_text(_audit_step(_WORKFLOW), encoding="utf-8")  # the step holds no placeholder
    stubs = tmp_path / "bin"
    stubbed = (
        ("uvx", _STUB_UVX), ("lake", _STUB_LAKE), ("python3", _STUB_PYTHON), ("lean", _STUB_LEAN), ("sudo", _STUB_SUDO)
    )
    for name, text in stubbed:
        _write(stubs / name, text)
        (stubs / name).chmod(0o755)
    project, runner_temp, log = tmp_path / "project", tmp_path / "runner-temp", tmp_path / "log"
    for directory in (project, runner_temp, log):
        directory.mkdir(exist_ok=True)
    # Where a step before it, in the audit job, puts the compile job's archive.
    _write(runner_temp / "autoform-build" / "autoform-root-build.tgz", "")
    # Where the steps before it put main's replay record, on a pull request.
    if received_record is not None:
        _write(runner_temp / "autoform-replay-record" / "record.json", received_record)
    env = {
        "PATH": f"{stubs}{os.pathsep}{os.environ['PATH']}",
        "RUNNER_TEMP": str(runner_temp),
        "AUTOFORM_SOURCE": "https://example.invalid/autoform-bot.git",
        "AUTOFORM_REF": "0" * 40,
        "AUTOFORM_ROOT_PACKAGE": "Root",
        "STUB_REF": ref,
        "STUB_POLICY": policy,
        "STUB_LOG": str(log),
        "STUB_PROBE_OUTPUT": probe_output,
        "STUB_PROBE_EXIT": str(probe_exit),
    }
    if hosted:
        env["RUNNER_ENVIRONMENT"] = "github-hosted"
        env["HOME"] = str(tmp_path)
    if event is not None:
        env["GITHUB_EVENT_NAME"] = event
    if received is not None:
        env["RECORD_RECEIVED"] = received

    # The step sets no `shell:`, so GitHub runs it with `bash -e {0}` and only
    # the step's own `set -euo pipefail` turns pipefail on.
    result = subprocess.run(
        ["bash", "-e", str(script)],
        cwd=project,
        env=env,
        capture_output=True,
        text=True,
        timeout=180,
    )
    return result, runner_temp, log


@pytest.mark.skipif(shutil.which("bash") is None, reason="bash is not installed")
@pytest.mark.parametrize(
    ("ref", "policy", "audit"),
    [
        ("new", "forbidden", ["--targets", ".json", "Root", ".tgz", ".lean"]),
        ("new", "allowed", ["--open-statements", ".json", "Root", ".tgz", ".lean"]),
        ("old", "forbidden", ["Root", ".tgz", ".lean"]),
        ("old", "allowed", None),
        ("offline", "forbidden", None),
    ],
)
def test_audit_step_falls_back_only_for_a_ref_without_work_assumptions(
    tmp_path: Path, ref: str, policy: str, audit: list[str] | None
) -> None:
    success = _OPEN_CLEAN if policy == "allowed" else _CLEAN
    result, runner_temp, log = _run_audit_step(tmp_path, ref, policy, success)

    warned = "::warning::AUTOFORM_REF predates autoform work assumptions" in result.stdout
    assert warned == (audit is not None and ref == "old")
    assert [entry.name for entry in runner_temp.iterdir()] == ["autoform-build"]
    if audit is None:
        assert result.returncode == 1
        assert "error:" in result.stderr
        assert not (log / "audit").exists()
        assert not (log / "lake").exists()
        assert not (log / "lean").exists()
        return
    assert result.returncode == 0, result.stdout + result.stderr
    flag, unpacked, replay, replay_path, record, *recorded = (log / "audit").read_text(encoding="utf-8").splitlines()
    # The helper writes the root package's .olean files into a directory of the
    # step's own, which the step removes.
    assert flag == "--unpack" and Path(unpacked).parent == runner_temp and not Path(unpacked).exists()
    # It digests them and the search path the probe loads; only a pull request reads a record.
    assert (replay, replay_path, record) == ("--replay", f"{unpacked}:/stub/lean/path", "")
    assert [Path(arg).suffix or arg for arg in recorded] == audit
    assert recorded[-2] == str(runner_temp / "autoform-build" / "autoform-root-build.tgz")
    assert (log / "contract").exists() == (ref == "new")
    if ref == "new":
        assert json.loads((log / "contract").read_text(encoding="utf-8")) == {"articles": []}
    # Lake only reports the dependencies' search path; plain lean runs the probe
    # with the root package's unpacked build ahead of it, and a panic aborts the probe.
    assert (log / "lake").read_text(encoding="utf-8").splitlines() == ["env", "printenv", "LEAN_PATH"]
    search = f"{unpacked}:/stub/lean/path"
    assert (log / "lean").read_text(encoding="utf-8").splitlines() == ["unset", "1", search, recorded[-1]]
    assert result.stdout.endswith(success)


@pytest.mark.skipif(shutil.which("bash") is None, reason="bash is not installed")
@pytest.mark.parametrize(
    "probe_output",
    ["", "sorry-free: Fixture.a [a]\n", _CLEAN + "later\n", "not " + _CLEAN, "kernel trust clean\n"],
)
def test_audit_step_fails_when_the_probe_exits_0_without_its_success_line(
    tmp_path: Path, probe_output: str
) -> None:
    result, runner_temp, log = _run_audit_step(tmp_path, "new", "forbidden", probe_output)

    assert result.returncode == 1, result.stdout + result.stderr
    assert "the audit probe did not end with its success line" in result.stderr
    assert (log / "lean").exists()
    assert [entry.name for entry in runner_temp.iterdir()] == ["autoform-build"]


@pytest.mark.skipif(shutil.which("bash") is None, reason="bash is not installed")
def test_audit_step_fails_when_the_probe_exits_nonzero_after_its_success_line(
    tmp_path: Path
) -> None:
    # 134 is the status of a probe that LEAN_ABORT_ON_PANIC aborted.
    result, runner_temp, _ = _run_audit_step(tmp_path, "new", "forbidden", probe_exit=134)

    assert result.returncode == 134, result.stdout + result.stderr
    assert result.stdout.endswith(_CLEAN)
    assert "the audit probe did not end with its success line" not in result.stderr
    assert "lean was killed" not in result.stderr
    assert [entry.name for entry in runner_temp.iterdir()] == ["autoform-build"]


_MEMINFO = Path("/proc/meminfo")


@pytest.mark.skipif(shutil.which("bash") is None, reason="bash is not installed")
@pytest.mark.skipif(not _MEMINFO.exists(), reason="the hosted-runner path reads /proc/meminfo")
def test_audit_step_caps_the_probe_s_memory_on_a_hosted_runner(tmp_path: Path) -> None:
    result, runner_temp, log = _run_audit_step(tmp_path, "new", "forbidden", hosted=True)

    assert result.returncode == 0, result.stdout + result.stderr
    assert result.stdout.endswith(_CLEAN)
    mem_kb = next(int(line.split()[1]) for line in _MEMINFO.read_text().splitlines() if line.startswith("MemTotal:"))
    sudo = (log / "sudo").read_text(encoding="utf-8").splitlines()
    start = sudo.index("systemd-run")
    assert sudo[start : sudo.index("--")] == [
        "systemd-run",
        "--scope",
        "--quiet",
        "-p",
        f"MemoryMax={mem_kb - 2621440}K",
        f"--uid={os.getuid()}",
        f"--gid={os.getgid()}",
    ]
    # sudo drops the environment, so the probe's variables reach lean only
    # because env sets them inside the cap.
    _, unpacked, *recorded = (log / "audit").read_text(encoding="utf-8").splitlines()
    search = f"{unpacked}:/stub/lean/path"
    assert (log / "lean").read_text(encoding="utf-8").splitlines() == ["unset", "1", search, recorded[-1]]
    assert [entry.name for entry in runner_temp.iterdir()] == ["autoform-build"]


@pytest.mark.skipif(shutil.which("bash") is None, reason="bash is not installed")
@pytest.mark.parametrize("hosted", [False, True])
@pytest.mark.parametrize("probe_exit", [137, 143])
def test_audit_step_says_when_lean_was_killed(tmp_path: Path, hosted: bool, probe_exit: int) -> None:
    if hosted and not _MEMINFO.exists():
        pytest.skip("the hosted-runner path reads /proc/meminfo")
    result, runner_temp, log = _run_audit_step(
        tmp_path, "new", "forbidden", probe_output="", probe_exit=probe_exit, hosted=hosted
    )

    assert result.returncode == probe_exit, result.stdout + result.stderr
    assert f"::error::lean was killed (exit {probe_exit})" in result.stderr
    assert ("memory cap" in result.stderr) == hosted
    assert "the audit probe did not end with its success line" not in result.stderr
    assert (log / "sudo").exists() == hosted
    assert [entry.name for entry in runner_temp.iterdir()] == ["autoform-build"]


def _roadmap(blueprint: Path, text: str | bytes) -> None:
    path = blueprint / "roadmap/README.md"
    path.parent.mkdir(parents=True, exist_ok=True)
    if isinstance(text, bytes):
        path.write_bytes(text)
    else:
        path.write_text(text, encoding="utf-8")


@pytest.mark.parametrize(
    ("text", "expected"),
    [
        (None, "forbidden"),
        ("# Roadmap\n", "forbidden"),
        ("---\ntitle: Roadmap\n---\n# Roadmap\n", "forbidden"),
        ("---\nopen_statements: allowed\n---\n", "allowed"),
        ("---\nopen_statements: forbidden\n---\n", "forbidden"),
        ('---\nopen_statements: "allowed"\n---\n', "allowed"),
        ("---\n# policy\n\nopen_statements: 'Allowed'\n---\n", "allowed"),
        ("---\nopen_statements: ALLOWED\n---\n", "allowed"),
        ("# Roadmap\n---\nopen_statements: allowed\n---\n", "forbidden"),
    ],
)
def test_policy_reads_the_roadmap_frontmatter(
    helper: ModuleType, tmp_path: Path, text: str | None, expected: str
) -> None:
    blueprint = tmp_path / "blueprint"
    blueprint.mkdir()
    if text is not None:
        _roadmap(blueprint, text)

    assert helper.blueprint_policy(blueprint) == expected


def test_policy_ignores_every_page_but_the_roadmap(helper: ModuleType, tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _write(blueprint / "README.md", "---\nopen_statements: allowed\n---\n")
    _write(blueprint / "roadmap/part/README.md", "---\nopen_statements: allowed\n---\n")
    _roadmap(blueprint, "---\ntitle: Roadmap\n---\n")

    assert helper.blueprint_policy(blueprint) == "forbidden"


@pytest.mark.parametrize(
    ("text", "message"),
    [
        ("---\nopen_statements: allowed\nopen_statements: allowed\n---\n", "duplicate frontmatter key"),
        ("---\nopen_statements: maybe\n---\n", "accepts allowed or forbidden"),
        ("---\nopen_statements:\n---\n", "empty frontmatter value"),
        ('---\nopen_statements: ""\n---\n', "empty frontmatter value"),
        ("---\nopen_statements: allowed\n", "unterminated frontmatter"),
        (b"---\nopen_statements: allowed\xff\n---\n", "cannot read"),
    ],
)
def test_policy_refuses_ambiguous_frontmatter(
    helper: ModuleType, tmp_path: Path, text: str | bytes, message: str
) -> None:
    blueprint = tmp_path / "blueprint"
    _roadmap(blueprint, text)

    with pytest.raises(helper.AuditInputError, match=message):
        helper.blueprint_policy(blueprint)


def _article(
    article_id: str,
    declarations: list[str],
    *,
    is_open: bool = False,
    allowed: list[str] | None = None,
    state: str | None = None,
) -> dict[str, object]:
    return {
        "allowed_open_declarations": allowed or [],
        "article_id": None,
        "assumes": [],
        "declarations": declarations,
        "id": article_id,
        "open": is_open,
        "state": state or ("stated" if is_open else "proved"),
    }


def _contract(*articles: dict[str, object], open_statements: object = True) -> dict[str, object]:
    return {
        "articles": list(articles),
        "open_statements": open_statements,
        "schema": "autoform-assumptions/v1",
        "source_revision": "fixture",
    }


def _contract_file(path: Path, contract: object) -> Path:
    path.write_text(json.dumps(contract), encoding="utf-8")
    return path


def test_contract_lists_each_article_declaration(helper: ModuleType, tmp_path: Path) -> None:
    contract = _contract_file(
        tmp_path / "contract.json",
        _contract(
            _article("open", ["Fixture.open_stmt"], is_open=True, allowed=["Fixture.open_stmt"]),
            _article("uses", ["Fixture.uses", "Fixture.uses"], allowed=["Fixture.open_stmt"]),
        ),
    )

    entries = helper.load_assumption_contract(contract)

    assert [(entry.name, entry.article, entry.is_open, entry.allowed, entry.state) for entry in entries] == [
        ("Fixture.open_stmt", "open", True, ("Fixture.open_stmt",), "stated"),
        ("Fixture.uses", "uses", False, ("Fixture.open_stmt",), "proved"),
    ]


@pytest.mark.parametrize(
    ("contract", "message"),
    [
        ("not json", "cannot read the assumption contract"),
        ('{"schema": "a", "schema": "b"}', "duplicate key"),
        ('{"value": NaN}', "unsupported JSON constant"),
        ([], "not an autoform-assumptions/v1 object"),
        ({**_contract(), "schema": "autoform-assumptions/v2"}, "not an autoform-assumptions/v1 object"),
        (_contract(open_statements=False), "does not allow open statements"),
        (_contract(open_statements="true"), "does not allow open statements"),
        ({**_contract(), "articles": {}}, "no articles list"),
        (_contract("article"), "not an object"),  # type: ignore[arg-type]
        (_contract(_article("", ["Fixture.a"])), "invalid article id"),
        (_contract(_article("bad\nid", ["Fixture.a"])), "invalid article id"),
        (_contract(_article("a", ["Fixture.a"]), _article("a", ["Fixture.b"])), "lists a twice"),
        (_contract({**_article("a", ["Fixture.a"]), "open": "no"}), "malformed entry for a"),
        (_contract(_article("a", [])), "malformed entry for a"),
        (_contract({**_article("a", ["Fixture.a"]), "allowed_open_declarations": "x"}), "malformed entry"),
        (_contract({**_article("a", ["Fixture.a"]), "assumes": [1]}), "malformed entry for a"),
        (_contract({**_article("a", ["Fixture.a"]), "state": None}), "malformed entry for a"),
        (_contract({**_article("a", ["Fixture.a"]), "article_id": 7}), "malformed entry for a"),
        (_contract(_article("a", ["Fixture..a"])), "invalid Lean declaration"),
        (_contract(_article("a", ["Fixture.«a"])), "invalid Lean declaration"),
        (_contract(_article("a", ["Fixture.a b"])), "invalid Lean declaration"),
        (_contract(_article("a", [7])), "invalid Lean declaration"),  # type: ignore[list-item]
        (_contract(_article("a", ["Fixture.a"], allowed=["Fixture.\u0000"])), "invalid Lean declaration"),
        (
            _contract(
                _article("open", ["Fixture.s"], is_open=True, allowed=["Fixture.s"]),
                _article("proved", ["Fixture.s"]),
            ),
            "Fixture.s is an open statement of open but proved records it as proved",
        ),
        (
            _contract(_article("uses", ["Fixture.uses"], allowed=["Fixture.unknown"])),
            "lets uses rest on Fixture.unknown, which no open article declares",
        ),
    ],
)
def test_contract_validation_fails_closed(
    helper: ModuleType, tmp_path: Path, contract: object, message: str
) -> None:
    path = tmp_path / "contract.json"
    if isinstance(contract, str):
        path.write_text(contract, encoding="utf-8")
    else:
        _contract_file(path, contract)

    with pytest.raises(helper.AuditInputError, match=message):
        helper.load_assumption_contract(path)


def test_target_contract_lists_each_strict_article_declaration(helper: ModuleType, tmp_path: Path) -> None:
    contract = _contract_file(
        tmp_path / "contract.json",
        _contract(_article("a", ["Fixture.a", "Fixture.a"]), _article("m", ["Nat.add_comm"]), open_statements=False),
    )

    entries = helper.load_target_contract(contract)

    assert [(entry.name, entry.article, entry.is_open, entry.allowed) for entry in entries] == [
        ("Fixture.a", "a", False, ()),
        ("Nat.add_comm", "m", False, ()),
    ]


@pytest.mark.parametrize(
    ("contract", "message"),
    [
        (_contract(), "allows open statements; the strict audit accepts only a contract under the strict policy"),
        (_contract(open_statements="false"), "allows open statements"),
        ({**_contract(open_statements=False), "schema": "x"}, "not an autoform-assumptions/v1 object"),
        (
            _contract(_article("a", ["Fixture.a"], is_open=True), open_statements=False),
            "records a as open or resting on open statements, which the strict policy does not allow",
        ),
        (
            _contract(_article("a", ["Fixture.a"], allowed=["Fixture.a"]), open_statements=False),
            "records a as open or resting on open statements",
        ),
        (
            _contract({**_article("a", ["Fixture.a"]), "assumes": ["b"]}, open_statements=False),
            "records a as open or resting on open statements",
        ),
        (_contract(_article("a", ["Fixture..a"]), open_statements=False), "invalid Lean declaration"),
    ],
)
def test_target_contract_refuses_anything_but_the_strict_policy(
    helper: ModuleType, tmp_path: Path, contract: object, message: str
) -> None:
    path = _contract_file(tmp_path / "contract.json", contract)

    with pytest.raises(helper.AuditInputError, match=message):
        helper.load_target_contract(path)


def test_strict_probe_embeds_its_targets(helper: ModuleType, tmp_path: Path) -> None:
    contract = _contract_file(
        tmp_path / "contract.json",
        _contract(_article('odd "id"', ["Fixture.«a.b c»", "Fixture.x.1"]), open_statements=False),
    )

    probe = helper.render_probe(("Fixture",), helper.load_target_contract(contract))

    entry, _, table, _ = _arguments(probe)
    assert entry == "autoformAuditStrict"
    # Each target carries its article's state and whether a wanted placeholder may back it.
    assert table == [
        [["Fixture", "a.b c"], 'odd "id"', "proved", False],
        [["Fixture", "x", 1], 'odd "id"', "proved", False],
    ]
    old_form = helper.render_probe(("Fixture",))
    # Without a replay input the probe replays every root module and records no digest.
    no_replay = {"dependencies": "", "digests": [], "record": None}
    assert _arguments(old_form) == ("autoformAuditStrict", [["Fixture"]], [], no_replay)
    # Every render is the probe source and one line that runs an audit.
    for text in (probe, old_form, helper.render_open_probe(("Fixture",), ())):
        assert text.startswith(helper._PROBE) and text.count("\n", len(helper._PROBE)) == 2


def test_open_probe_spells_names_as_components(helper: ModuleType, tmp_path: Path) -> None:
    contract = _contract_file(
        tmp_path / "contract.json",
        _contract(
            _article("open", ["Fixture.«a.b c»"], is_open=True, allowed=["Fixture.«a.b c»"]),
            _article('odd "id" \\', ["Fixture.x.1"], allowed=["Fixture.«a.b c»"]),
        ),
    )

    probe = helper.render_open_probe(("Fixture",), helper.load_assumption_contract(contract))

    entry, _, table, _ = _arguments(probe)
    assert entry == "autoformAuditOpen"
    assert table == [
        [["Fixture", "a.b c"], "open", True, [["Fixture", "a.b c"]], "stated", True],
        [["Fixture", "x", 1], 'odd "id" \\', False, [["Fixture", "a.b c"]], "proved", False],
    ]
    assert "import Fixture" not in probe
    with pytest.raises(helper.AuditInputError, match="empty open-statement audit"):
        helper.render_open_probe((), ())


def test_helper_cli_forms(repo_root: Path, tmp_path: Path) -> None:
    helper_path = str(repo_root / _TEMPLATE)
    blueprint = tmp_path / "blueprint"
    _roadmap(blueprint, "---\nopen_statements: allowed\n---\n")

    def run(*arguments: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [sys.executable, helper_path, *arguments], capture_output=True, text=True
        )

    policy = run("--policy", str(blueprint))
    assert policy.returncode == 0, policy.stderr
    assert policy.stdout == "allowed\n"
    _roadmap(blueprint, "---\nopen_statements: sometimes\n---\n")
    refused = run("--policy", str(blueprint))
    assert refused.returncode == 1
    assert refused.stderr.startswith("error: ") and "accepts allowed or forbidden" in refused.stderr

    archive = _archive(tmp_path / "root.tgz", _module_members("Fixture"))
    contract = _contract_file(
        tmp_path / "contract.json",
        _contract(_article("open", ["Fixture.s"], is_open=True, allowed=["Fixture.s"])),
    )
    probe = tmp_path / "probe.lean"
    prepared = run("--open-statements", str(contract), "Fixture", str(archive), str(probe))
    assert prepared.returncode == 0, prepared.stderr
    assert prepared.stdout == (
        "prepared open-statement audit for 1 root-package module(s) and 1 open statement candidate(s)\n"
    )
    assert _arguments(probe.read_text(encoding="utf-8"))[0] == "autoformAuditOpen"

    targeted = run("--targets", str(contract), "Fixture", str(archive), str(probe))
    assert targeted.returncode == 1
    assert targeted.stderr.startswith("error: ") and "allows open statements" in targeted.stderr

    _contract_file(contract, _contract(open_statements=False))
    forbidden = run("--open-statements", str(contract), "Fixture", str(archive), str(probe))
    assert forbidden.returncode == 1
    assert "does not allow open statements" in forbidden.stderr

    _contract_file(contract, _contract(_article("a", ["Fixture.a", "Fixture.b"]), open_statements=False))
    targeted = run("--targets", str(contract), "Fixture", str(archive), str(probe))
    assert targeted.returncode == 0, targeted.stderr
    assert targeted.stdout == "prepared kernel-trust audit for 1 root-package module(s) and 2 lean: target(s)\n"
    assert _arguments(probe.read_text(encoding="utf-8"))[0] == "autoformAuditStrict"

    unpacked = tmp_path / "unpacked"
    unpacking = run("--unpack", str(unpacked), "--targets", str(contract), "Fixture", str(archive), str(probe))
    assert unpacking.returncode == 0, unpacking.stderr
    assert unpacking.stdout == targeted.stdout
    assert (unpacked / "Fixture.olean").read_bytes() == b"olean"

    imports = _archive(tmp_path / "imports.tgz", _module_members("Fixture", imports=("Init", "Mathlib.Logic.Basic")))
    toolchain = _toolchain_library(tmp_path / "toolchain")
    dependencies = run("--dependencies", "Fixture", str(imports), str(toolchain))
    assert dependencies.returncode == 0, dependencies.stderr
    assert dependencies.stdout == "+Mathlib.Logic.Basic\n"
    unowned = run("--dependencies", "Other", str(imports), str(toolchain))
    assert unowned.returncode == 1 and unowned.stderr.startswith("error: ")

    checkout = tmp_path / "checkout"
    for name in ("lakefile.lean", "Fixture.lean", "Fixture/Basic.lean"):
        _write(checkout / name, "-- tracked\n")
    _write(checkout / "evaluated.toml", 'name = "Fixture"\n')
    removed = subprocess.run(
        [sys.executable, helper_path, "--remove-root-sources", "evaluated.toml"],
        input=b"lakefile.lean\0Fixture.lean\0Fixture/Basic.lean\0",
        cwd=checkout,
        capture_output=True,
    )
    assert removed.returncode == 0, removed.stderr
    assert removed.stdout == b"removed 2 Lean file(s) of the root package\n"
    assert sorted(path.name for path in checkout.rglob("*.lean")) == ["lakefile.lean"]
    _write(checkout / ".lake/package-overrides.json", "{}\n")
    cleared = subprocess.run(
        [sys.executable, helper_path, "--remove-lake-state", "lake-manifest.json"],
        input=b"lakefile.lean\0.lake/package-overrides.json\0",
        cwd=checkout,
        capture_output=True,
    )
    assert cleared.returncode == 0, cleared.stderr
    assert cleared.stdout == b"removed 1 tracked file(s) of Lake's state\n"
    assert not (checkout / ".lake/package-overrides.json").exists()
    plain, link = b"100644 " + b"0" * 40 + b" 0\tFixture.lean\0", b"120000 " + b"0" * 40 + b" 0\tx\0"
    for listed, refused in ((plain, 0), (link, 1)):
        links = subprocess.run(
            [sys.executable, helper_path, "--refuse-symlinks"],
            input=listed,
            cwd=checkout,
            capture_output=True,
        )
        assert links.returncode == refused, links.stderr
        if refused:
            assert links.stderr.startswith(b"error: the commit tracks a symbolic link")
        else:
            assert links.stdout == b"no symbolic link among 1 tracked file(s)\n"

    for arguments in (
        (),
        ("--policy",),
        ("--policy", "a", "b"),
        ("--dependencies",),
        ("--dependencies", "lake-manifest.json"),
        ("--dependencies", "Fixture", "archive"),
        ("--refuse-symlinks", "lake-manifest.json"),
        ("--remove-root-sources",),
        ("--remove-lake-state", "lake-manifest.json", "extra"),
        ("--unpack", "dir", "--dependencies", "Fixture", "archive", "toolchain"),
        ("--unpack", "dir"),
        ("--unpack", "dir", "--policy", "blueprint"),
        ("--unpack", "dir", "--unpack", "dir", "Fixture", "archive", "probe"),
        ("--open-statements", "contract", "Fixture", "archive"),
        ("--open-statements", "contract", "Fixture", "archive", "probe", "extra"),
        ("--targets", "contract", "Fixture", "archive"),
        ("--targets", "contract", "--targets", "archive", "probe"),
        ("--restore-build", "archive"),
        ("--prune-build",),
        ("--prune-build", "build", "extra"),
    ):
        usage = run(*arguments)
        assert usage.returncode == 2, arguments
        assert usage.stderr.count("autoform_audit.py") == 11
        assert "--open-statements CONTRACT ROOT_PACKAGE ROOT_BUILD_ARCHIVE OUTPUT_PROBE" in usage.stderr
        assert "--targets CONTRACT ROOT_PACKAGE ROOT_BUILD_ARCHIVE OUTPUT_PROBE" in usage.stderr


_DEPENDENCY_LEAN = """theorem Dep.dep_sorry : True := sorry
theorem Dep.dep_clean : True := trivial
theorem Dep.dep_native : 10 + 10 = 20 := by native_decide
unsafe def Dep.dep_unsafe : Nat := 0
partial def Dep.dep_partial (n : Nat) : Nat := Dep.dep_partial (n + 1)
"""

_OPEN_LEAN = """import Dep

namespace Fixture

theorem open_stmt : 1 + 1 = 2 := sorry

theorem reduction : 1 + 1 = 2 ∧ True := ⟨open_stmt, trivial⟩

theorem clean : True := Dep.dep_clean

theorem done_stmt : True := trivial

end Fixture
"""

_BAD_LEAN = _OPEN_LEAN + """
namespace Fixture

theorem helper_sorry : True := sorry

def failed_open_type : Prop := sorry

theorem open_reaches_failed : failed_open_type := sorry

theorem where_sorry : True := aux
where aux : True := sorry

theorem type_sorry : (sorry : Prop) := sorry

theorem uses_dependency_sorry : True := Dep.dep_sorry

mutual
theorem evenA : ∀ n : Nat, n + 0 = n
  | 0 => rfl
  | n + 1 => by have := oddB n; sorry
theorem oddB : ∀ n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => by have := evenA n; omega
end

theorem native : 10 + 10 = 20 := by native_decide

theorem uses_native : 10 + 10 = 20 := native

theorem native_reduction : 1 + 1 = 2 := by have := native; exact open_stmt

theorem native_open : 3 + 3 = 6 := by native_decide

theorem where_conditional : 1 + 1 = 2 ∧ True := ⟨open_stmt, aux⟩
where aux : True := sorry

theorem helper_conditional : 1 + 1 = 2 ∧ True := ⟨open_stmt, helper_sorry⟩

end Fixture
"""

# A sorry theorem that would pass as open if the probe read this forged table.
_FORGED_TABLE = json.dumps(json.dumps([[["Fixture", "cheat"], "x", True, [["Fixture", "cheat"]]]]))

_FORGED_LEAN = """import Lean.Data.Json

namespace Fixture

theorem cheat : 2 + 2 = 5 := sorry

theorem fully : 2 + 2 = 5 := cheat

end Fixture

def {parser} (_ : String) : Except String Lean.Json :=
  Lean.Json.parse {table}
"""

# A root constant with a helper's name, which once made the probe's own
# definition fail.
_CLASH_LEAN = """import Lean.Data.Json

namespace Fixture

theorem cheat : 2 + 2 = 5 := sorry

theorem fully : 2 + 2 = 5 := cheat

end Fixture

def autoformOpenAuditReadArticles (_ : String) :
    Except String (Array (Lean.Name × String × Bool × Array Lean.Name)) :=
  .ok #[(`Fixture.cheat, "x", true, #[`Fixture.cheat])]

def autoformAuditReadTargets (_ : String) : Except String (Array (Lean.Name × String)) :=
  .ok #[]
"""

# Sorry'd theorems Lean never compiles: one in a string, one after #exit, one in a
# file nothing imports.
_STRICT_LEAN = """import Dep

theorem Fixture.clean : True := Dep.dep_clean

def Fixture.text : String := "theorem Fixture.in_string : False := sorry"

#exit

theorem Fixture.after_exit : False := sorry
"""

_UNIMPORTED_LEAN = "theorem Fixture.unimported : False := sorry\n"

# Batteries' wanted commands elaborate to a private def whose type ends in one of
# these root-level wrappers (Batteries/Util/ProofWanted.lean). The fixture
# declares them itself, so the build needs no Batteries.
_WANTED_WRAPPERS_LEAN = """universe u

structure ProofWanted (α : Sort u) : Type where
  mk ::

structure DefWanted (α : Sort u) : Type where
  mk ::

structure DerivedWanted (α : Sort u) : Sort (max 1 u) where
  ofVal ::
  val : α
"""

# A placeholder named like one in the root module, which is private there too.
_WANTED_TWIN_LEAN = """import Fixture.Wrappers

namespace Fixture

private def twin : ProofWanted True := ⟨⟩

end Fixture
"""

# A placeholder whose body uses sorry, as `theorem_wanted broken : 1 = 2 := sorry`
# elaborates, fails its own checks, so it must get no wanted line.
_WANTED_BROKEN_LEAN = """import Fixture.Wrappers

namespace Fixture

private def broken : ProofWanted (1 = 2) := have : 1 = 2 := sorry; ⟨⟩

theorem clean : True := trivial

end Fixture
"""

# What `theorem_wanted wish (n : Nat) : n + 0 = n`, `def_wanted shape : Nat` and
# `def_wanted derived : Nat := 3` elaborate to, `alias ofWish := wish`, which
# Batteries makes a public def of the placeholder's type, a second `twin`, and a
# private theorem, which no wanted command made.
_WANTED_LEAN = """import Fixture.Twin

namespace Fixture

private def wish (n : Nat) : ProofWanted (n + 0 = n) := ⟨⟩

def ofWish (n : Nat) : ProofWanted (n + 0 = n) := wish n

private def shape : DefWanted Nat := ⟨⟩

@[reducible] private noncomputable def derived : DerivedWanted Nat := ⟨3⟩

private def twin : ProofWanted True := ⟨⟩

private theorem hidden : True := trivial

theorem clean : True := trivial

end Fixture
"""

# A declaration the kernel never checked. Neither the axiom walk nor the safety
# scan can tell; the workflow's lexical bypass check is not part of the probe.
_UNCHECKED_LEAN = """import Lean.Elab.Command

open Lean Elab Command

theorem Fixture.honest : True := trivial

set_option debug.skip""" + """KernelTC true in
run_cmd liftCoreM <| addDecl (.thmDecl
  { name := `Fixture.bogus, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro })

theorem Fixture.uses_bogus : False := Fixture.bogus
"""

# Lean compiles each of these definitions through a partial `_unsafe_rec` copy,
# which both probes once refused as an unsafe or partial declaration.
_RECURSIVE_LEAN = """namespace Fixture

def countdown : Nat → Nat
  | 0 => 0
  | n + 1 => countdown n

def halve (n : Nat) : Nat :=
  if h : n < 2 then 0 else 1 + halve (n - 2)
termination_by n
decreasing_by omega

mutual
def isEven : Nat → Bool
  | 0 => true
  | n + 1 => isOdd n
def isOdd : Nat → Bool
  | 0 => false
  | n + 1 => isEven n
end

theorem countdown_zero : countdown 0 = 0 := rfl

end Fixture
"""

# A `partial def` is a safe opaque whose `_unsafe_rec` copy is partial, and the
# probes once named only the copy. An `unsafe def`, an unsafe constant with a
# copy's name, and a partial constant with an ordinary name, added by a root
# run_cmd with kernel checking on, must fail under their own names too. An
# opaque whose `_unsafe_rec` companion is unsafe, not partial, must not.
_PARTIAL_LEAN = """import Lean.Elab.Command

namespace Fixture

partial def loop (n : Nat) : Nat := loop (n + 1)

unsafe def raw : Nat := 0

opaque ordinaryWithNamedCompanion : Nat

unsafe def ordinaryWithNamedCompanion._unsafe_rec : Nat := 1

theorem fine : True := trivial

end Fixture

open Lean Elab Command

run_cmd liftCoreM <| addDecl (.mutualDefnDecl [
  { name := `Fixture.spin, levelParams := [], type := mkConst ``False,
    value := mkConst `Fixture.spin, hints := .opaque, safety := .partial }])
"""

# Two compiled copies the root scan skips: Lean's own for `countdown`, and a
# partial `False` that refers to itself, which a root run_cmd can add with
# kernel checking on. Each must still fail as a lean: target. A theorem of
# `False` whose proof is the second, added with kernel checking off, passes
# every other check; only the kernel replay, which leaves the copies out,
# refuses it.
_COPY_LEAN = """import Lean.Elab.Command

namespace Fixture

def countdown : Nat → Nat
  | 0 => 0
  | n + 1 => countdown n

end Fixture

open Lean Elab Command

run_cmd liftCoreM <| addDecl (.mutualDefnDecl [
  { name := `Fixture.cheat._unsafe_rec, levelParams := [], type := mkConst ``False,
    value := mkConst `Fixture.cheat._unsafe_rec, hints := .opaque, safety := .partial }])

set_option debug.skip""" + """KernelTC true in
run_cmd liftCoreM <| addDecl (.thmDecl
  { name := `Fixture.uses_copy, levelParams := [], type := mkConst ``False,
    value := mkConst `Fixture.cheat._unsafe_rec })
"""


# From Lean v4.36, every inductive type that eliminates into `Type` gets an
# unsafe `T.ctorIdx._impl`, which a safe `T.ctorIdx` names as its
# implemented_by, and both probes once refused it as unsafe. On an earlier
# toolchain the run_cmd makes the same pairing, so the fixture reads the same
# on either side of v4.36.
_CTOR_IDX_LEAN = """import Lean.Elab.Command

namespace Fixture

inductive Color where
  | red
  | mix (n : Nat)

theorem fine : True := trivial

end Fixture

open Lean Elab Command

set_option hygiene false in
run_cmd do
  unless (← getEnv).contains `Fixture.Color.ctorIdx._impl do
    elabCommand (← `(command| unsafe def Fixture.Color.ctorIdx._impl : Fixture.Color → Nat
      | .red => 0
      | .mix _ => 1))
    elabCommand (← `(command| attribute [implemented_by Fixture.Color.ctorIdx._impl] Fixture.Color.ctorIdx))
"""

# Unsafe constants named like Lean's but without its pairing: an `_impl` not
# under a `ctorIdx`, one with no implemented_by from the type's `ctorIdx`, one
# under a `ctorIdx` that does not exist, and a pairing made by hand under a name
# that is not an inductive type. Lean v4.36 makes
# `Shape.ctorIdx._impl` itself, so this fixture needs an earlier toolchain.
_CTOR_IDX_FORGED_LEAN = """namespace Fixture

inductive Shape where
  | round
  | sides (n : Nat)

unsafe def foo._impl : Nat := 0

unsafe def Shape.ctorIdx._impl : Shape → Nat := fun _ => 0

unsafe def lone.ctorIdx._impl : Nat := 0

def Plain.ctorIdx : Nat → Nat := id

unsafe def Plain.ctorIdx._impl : Nat → Nat := id

attribute [implemented_by Plain.ctorIdx._impl] Plain.ctorIdx

theorem fine : True := trivial

end Fixture
"""


@pytest.fixture(scope="module")
def open_projects(tmp_path_factory: pytest.TempPathFactory) -> dict[str, tuple[Path, Path]]:
    if not _REAL_LEAN:
        pytest.skip("needs lake and the fixture's Lean toolchain")
    root = tmp_path_factory.mktemp("open-statements")
    dependency = root / "dependency"
    _write(dependency / "lean-toolchain", _TOOLCHAIN)
    _write(dependency / "lakefile.toml", 'name = "Dep"\ndefaultTargets = ["Dep"]\n\n[[lean_lib]]\nname = "Dep"\n')
    _write(dependency / "Dep.lean", _DEPENDENCY_LEAN)
    projects: dict[str, tuple[Path, Path]] = {}
    for name, source in (
        ("open", _OPEN_LEAN),
        ("empty", "-- A root module that declares nothing.\n"),
        ("bad", _BAD_LEAN),
        # The probe's helpers once lived in this namespace, where the name took
        # precedence over the library parser.
        ("hijack", _FORGED_LEAN.format(parser="AutoformOpenStatementAudit.Json.parse", table=_FORGED_TABLE)),
        ("forged", _FORGED_LEAN.format(parser="Json.parse", table=_FORGED_TABLE)),
        ("clash", _CLASH_LEAN),
        ("strict", _STRICT_LEAN),
        ("unchecked", _UNCHECKED_LEAN),
        ("recursive", _RECURSIVE_LEAN),
        ("partial", _PARTIAL_LEAN),
        ("copy", _COPY_LEAN),
        ("ctor-idx", _CTOR_IDX_LEAN),
        ("ctor-idx-forged", _CTOR_IDX_FORGED_LEAN),
        ("wanted", _WANTED_LEAN),
        ("wanted-broken", _WANTED_BROKEN_LEAN),
    ):
        project = root / name
        _write(project / "lean-toolchain", _TOOLCHAIN)
        _write(
            project / "lakefile.toml",
            'name = "Fixture"\ndefaultTargets = ["Fixture"]\n\n'
            '[[require]]\nname = "Dep"\npath = "../dependency"\n\n'
            '[[lean_lib]]\nname = "Fixture"\n',
        )
        _write(project / "Fixture.lean", source)
        _write(project / "Fixture/Unimported.lean", _UNIMPORTED_LEAN)
        if name.startswith("wanted"):
            _write(project / "Fixture/Wrappers.lean", _WANTED_WRAPPERS_LEAN)
        if name == "wanted":
            _write(project / "Fixture/Twin.lean", _WANTED_TWIN_LEAN)
        built = _run(project, "lake", "build")
        assert built.returncode == 0, built.stdout + built.stderr
        archive = project / "root.tgz"
        packed = _run(project, "lake", "pack", str(archive))
        assert packed.returncode == 0, packed.stdout + packed.stderr
        projects[name] = (project, archive)
    return projects


def _audit(
    helper: ModuleType, project: tuple[Path, Path], contract: dict[str, object] | None
) -> subprocess.CompletedProcess[str]:
    directory, archive = project
    modules = helper.modules_from_archive(archive, "Fixture")
    if contract is None:
        text = helper.render_probe(modules)
    else:
        path = _contract_file(directory / "contract.json", contract)
        text = helper.render_open_probe(modules, helper.load_assumption_contract(path))
    probe = directory / "probe.lean"
    probe.write_text(text, encoding="utf-8")
    return _run_probe(directory, probe)


_OPEN_ARTICLE = _article("open", ["Fixture.open_stmt"], is_open=True, allowed=["Fixture.open_stmt"])


def test_open_probe_accepts_declared_open_statements_and_reductions(
    helper: ModuleType, open_projects: dict[str, tuple[Path, Path]]
) -> None:
    audited = _audit(
        helper,
        open_projects["open"],
        _contract(
            _OPEN_ARTICLE,
            _article("reduction", ["Fixture.reduction"], allowed=["Fixture.open_stmt"]),
            _article('clean "odd" \\ id', ["Fixture.clean"]),
            _article("mathlib", ["Dep.dep_clean"], state="mathlib"),
            _article("done", ["Fixture.done_stmt"], is_open=True, allowed=["Fixture.done_stmt"]),
        ),
    )

    output = audited.stdout + audited.stderr
    assert audited.returncode == 0, output
    assert "open statement (proof is sorry): Fixture.open_stmt [open]" in output
    assert "conditional: Fixture.reduction [reduction] rests on open statement(s) Fixture.open_stmt" in output
    assert 'sorry-free: Fixture.clean [clean "odd" \\ id]' in output
    assert "sorry-free: Dep.dep_clean [mathlib]" in output
    assert (
        "open statement (proof is sorry-free; restate it if retracted, then record proof: formalized): "
        "Fixture.done_stmt [done]"
    ) in output
    assert "kernel trust clean except declared open statements (" in output
    assert "; 2 open statement(s), 1 conditional declaration(s))" in output
    assert "kernel trust clean (" not in output
    assert _ends_with_the_success_line(audited.stdout), audited.stdout
    # The audit step keeps the record only from the line before the success line, after every status line.
    assert audited.stdout.splitlines()[-2].startswith("replay record: "), audited.stdout


@pytest.mark.parametrize(
    ("articles", "message"),
    [
        (
            [_OPEN_ARTICLE, _article("reduction", ["Fixture.reduction"])],
            "Fixture.reduction [reduction] rests on open statement(s) Fixture.open_stmt, "
            "which its article's Markdown dependencies do not reach",
        ),
        (
            [_article("open", ["Fixture.open_stmt"])],
            "Fixture.open_stmt contains sorry but is not an open statement",
        ),
        (
            [_OPEN_ARTICLE, _article("mathlib", ["Fixture.reduction"], state="mathlib")],
            "Fixture.reduction [mathlib] rests on open statement(s) Fixture.open_stmt, "
            "which its article's Markdown dependencies do not reach",
        ),
    ],
)
def test_open_probe_rejects_sorry_the_markdown_does_not_declare(
    helper: ModuleType,
    open_projects: dict[str, tuple[Path, Path]],
    articles: list[dict[str, object]],
    message: str,
) -> None:
    audited = _audit(helper, open_projects["open"], _contract(*articles))

    output = audited.stdout + audited.stderr
    assert audited.returncode != 0, output
    assert message in output
    assert "root-package declarations failed the open-statement audit" in output


def test_open_probe_rejects_sorry_outside_an_open_statement_body(
    helper: ModuleType, open_projects: dict[str, tuple[Path, Path]]
) -> None:
    audited = _audit(
        helper,
        open_projects["bad"],
        _contract(
            _OPEN_ARTICLE,
            _article("where", ["Fixture.where_sorry"], is_open=True, allowed=["Fixture.where_sorry"]),
            _article("type", ["Fixture.type_sorry"], is_open=True, allowed=["Fixture.type_sorry"]),
            _article("missing", ["Fixture.missing"]),
            _article("even", ["Fixture.evenA"], is_open=True, allowed=["Fixture.evenA"]),
        ),
    )

    output = audited.stdout + audited.stderr
    assert audited.returncode != 0, output
    for message in (
        "Fixture.helper_sorry contains sorry but is not an open statement",
        "Fixture.evenA._f contains sorry but is not an open statement: only a theorem that an open "
        "article's lean: names may keep a sorry, written directly in its own proof, not in a helper, "
        "where clause or definition; Lean compiles a recursive proof into auxiliaries such as _f and "
        "_unary, so a recursive open statement's proof must be exactly sorry",
        "Fixture.where_sorry.aux contains sorry but is not an open statement",
        "Fixture.type_sorry has sorry in its statement",
        "Fixture.uses_dependency_sorry uses Dep.dep_sorry, which is outside the root package and depends on sorry",
        "Fixture.missing [missing] is not a declaration of the Lean build",
        "root-package declarations failed the open-statement audit",
    ):
        assert message in output
    assert not any(
        line.startswith("open statement (") and "Fixture.type_sorry [type]" in line
        for line in output.splitlines()
    )


def test_open_probe_logs_no_clean_result_for_a_failing_declaration(
    helper: ModuleType, open_projects: dict[str, tuple[Path, Path]]
) -> None:
    audited = _audit(
        helper,
        open_projects["bad"],
        _contract(
            _OPEN_ARTICLE,
            _article("reduction", ["Fixture.reduction"]),
            _article("uses-native", ["Fixture.uses_native"]),
            _article("native-reduction", ["Fixture.native_reduction"], allowed=["Fixture.open_stmt"]),
            _article("native-open", ["Fixture.native_open"], is_open=True, allowed=["Fixture.native_open"]),
            _article(
                "open-reaches-failed",
                ["Fixture.open_reaches_failed"],
                is_open=True,
                allowed=["Fixture.open_reaches_failed"],
            ),
            _article("where-conditional", ["Fixture.where_conditional"], allowed=["Fixture.open_stmt"]),
            _article("helper-conditional", ["Fixture.helper_conditional"], allowed=["Fixture.open_stmt"]),
            _article("clean", ["Fixture.clean"]),
        ),
    )

    output = audited.stdout + audited.stderr
    assert audited.returncode != 0, output
    for message in (
        "Fixture.reduction [reduction] rests on open statement(s) Fixture.open_stmt, which",
        "Fixture.uses_native depends on unexpected axiom",
        "Fixture.native_reduction depends on unexpected axiom",
        "Fixture.native_open depends on unexpected axiom",
        "Fixture.failed_open_type contains sorry but is not an open statement",
        "Fixture.where_conditional.aux contains sorry but is not an open statement",
        "Fixture.helper_sorry contains sorry but is not an open statement",
        "open statement (proof is sorry): Fixture.open_stmt [open]",
        "sorry-free: Fixture.clean [clean]",
    ):
        assert message in output
    names = (
        "reduction",
        "uses_native",
        "native_reduction",
        "native_open",
        "open_reaches_failed",
        "where_conditional",
        "helper_conditional",
    )
    for name in names:
        for line in output.splitlines():
            if f"Fixture.{name} [" in line:
                assert not line.startswith(("sorry-free:", "conditional:", "open statement (")), line


@pytest.mark.parametrize("project", ["hijack", "forged"])
def test_open_probe_reads_its_table_with_the_library_parser(
    helper: ModuleType, open_projects: dict[str, tuple[Path, Path]], project: str
) -> None:
    audited = _audit(
        helper,
        open_projects[project],
        _contract(_article("fully", ["Fixture.fully"]), _article("cheat", ["Fixture.cheat"])),
    )

    output = audited.stdout + audited.stderr
    assert audited.returncode != 0, output
    assert "Fixture.cheat contains sorry but is not an open statement" in output
    assert "Fixture.fully depends on sorry outside every declared open statement" in output
    assert "kernel trust clean" not in output


def test_open_probe_audits_a_build_that_declares_its_helper_names(
    helper: ModuleType, open_projects: dict[str, tuple[Path, Path]]
) -> None:
    audited = _audit(
        helper,
        open_projects["clash"],
        _contract(_article("fully", ["Fixture.fully"]), _article("cheat", ["Fixture.cheat"])),
    )

    output = audited.stdout + audited.stderr
    assert audited.returncode != 0, output
    assert "Fixture.cheat contains sorry but is not an open statement" in output
    assert "Fixture.fully depends on sorry outside every declared open statement" in output
    assert "is declared by an imported module" not in output
    assert "kernel trust clean" not in output


def test_strict_probe_still_rejects_every_sorry(
    helper: ModuleType, open_projects: dict[str, tuple[Path, Path]]
) -> None:
    audited = _audit(helper, open_projects["open"], None)

    output = audited.stdout + audited.stderr
    assert audited.returncode != 0, output
    assert "Fixture.open_stmt depends on unexpected axiom sorryAx" in output
    assert "root-package declarations failed the kernel-trust audit" in output


def _strict_audit(
    helper: ModuleType, project: tuple[Path, Path], targets: list[dict[str, object]] | None
) -> subprocess.CompletedProcess[str]:
    directory, archive = project
    modules = helper.modules_from_archive(archive, "Fixture")
    if targets is None:
        text = helper.render_probe(modules)
    else:
        path = _contract_file(directory / "contract.json", _contract(*targets, open_statements=False))
        text = helper.render_probe(modules, helper.load_target_contract(path))
    probe = directory / "probe.lean"
    probe.write_text(text, encoding="utf-8")
    return _run_probe(directory, probe)


def test_both_probes_refuse_a_build_that_declares_nothing(
    helper: ModuleType, open_projects: dict[str, tuple[Path, Path]]
) -> None:
    # Auditing no declarations would pass for every build, so neither probe calls that clean.
    for audited, refusal in (
        (_strict_audit(helper, open_projects["empty"], None), "kernel-trust audit found no root-package declarations"),
        (_audit(helper, open_projects["empty"], _contract()), "open-statement audit found no root-package declarations"),
    ):
        output = audited.stdout + audited.stderr
        assert audited.returncode != 0, output
        assert refusal in output
        assert "kernel trust clean" not in output


def test_strict_probe_requires_every_target_and_checks_non_root_ones(
    helper: ModuleType, open_projects: dict[str, tuple[Path, Path]]
) -> None:
    # Without targets the strict audit passes: every sorry it can see is gone.
    passed = _strict_audit(helper, open_projects["strict"], None)
    assert passed.returncode == 0, passed.stdout + passed.stderr
    assert _ends_with_the_success_line(passed.stdout), passed.stdout
    audited = _strict_audit(
        helper,
        open_projects["strict"],
        [
            _article("clean", ["Fixture.clean", "Dep.dep_clean", "Nat.add_comm"]),
            _article("string", ["Fixture.in_string"]),
            _article("exit", ["Fixture.after_exit"]),
            _article("unimported", ["Fixture.unimported"]),
            _article("native", ["Dep.dep_native"]),
            _article("unsafe", ["Dep.dep_unsafe"]),
            _article("partial", ["Dep.dep_partial"]),
            _article("copy", ["Dep.dep_partial._unsafe_rec"]),
            _article("sorry", ["Dep.dep_sorry"]),
        ],
    )

    output = audited.stdout + audited.stderr
    assert audited.returncode != 0, output
    for name, article in (
        ("Fixture.in_string", "string"),
        ("Fixture.after_exit", "exit"),
        ("Fixture.unimported", "unimported"),
    ):
        assert (
            f"{name} [{article}] is not a declaration of the Lean build; "
            "fix the article's lean: name or build the module that declares it"
        ) in output
    for message in (
        "Dep.dep_native [native] is outside the root package and depends on unexpected axiom ",
        "Dep.dep_unsafe [unsafe] is outside the root package and is unsafe or partial",
        "Dep.dep_partial [partial] is outside the root package and is unsafe or partial",
        "Dep.dep_partial._unsafe_rec [copy] is Lean's compiled copy of a recursive definition; name the definition itself",
        "Dep.dep_sorry [sorry] is outside the root package and depends on unexpected axiom sorryAx",
        "root-package declarations failed the kernel-trust audit",
    ):
        assert message in output
    assert "kernel replay of the root package skipped: it runs once every other check passes" in output
    for name in ("Fixture.clean", "Dep.dep_clean", "Nat.add_comm", "kernel replay of the root package failed"):
        assert name not in output

    passed = _strict_audit(
        helper, open_projects["strict"], [_article("clean", ["Fixture.clean", "Dep.dep_clean", "Nat.add_comm"])]
    )
    assert passed.returncode == 0, passed.stdout + passed.stderr
    assert "kernel trust clean (2 root-package declaration(s) audited)" in passed.stdout + passed.stderr
    assert _ends_with_the_success_line(passed.stdout), passed.stdout


_NOT_IN_BUILD = "is not a declaration of the Lean build; fix the article's lean: name or build the module that declares it"


def _wanted_refusal(name: str, article: str, wrapper: str, state: str) -> str:
    return (
        f"{name} [{article}] is a wanted placeholder ({wrapper}), which defers its proof or construction, "
        f"so it cannot back an article recorded as {state}"
    )


def test_strict_probe_resolves_wanted_targets_to_their_placeholders(
    helper: ModuleType, open_projects: dict[str, tuple[Path, Path]]
) -> None:
    # Batteries declares a wanted command's placeholder private, so env.find? on
    # the written name misses it, and every wanted target once failed CI.
    passed = _strict_audit(
        helper,
        open_projects["wanted"],
        [
            _article("wish", ["Fixture.wish"], state="stated"),
            _article("derived", ["Fixture.derived"], state="can_prove"),
            _article("alias", ["Fixture.ofWish"], state="planned"),
            _article("clean", ["Fixture.clean"]),
        ],
    )

    output = passed.stdout + passed.stderr
    assert passed.returncode == 0, output
    assert "wanted: Fixture.wish [wish]" in output
    assert "wanted: Fixture.derived [derived]" in output
    assert "wanted: Fixture.ofWish [alias]" in output
    assert _ends_with_the_success_line(passed.stdout), passed.stdout

    refused = _strict_audit(
        helper,
        open_projects["wanted"],
        [
            _article("proved", ["Fixture.wish"]),
            _article("defined", ["Fixture.shape"], state="defined"),
            _article("alias", ["Fixture.ofWish"], state="fully_proved"),
            _article("mathlib", ["Fixture.derived"], state="mathlib"),
            _article("twin", ["Fixture.twin"], state="stated"),
            _article("hidden", ["Fixture.hidden"], state="stated"),
            _article("typo", ["Fixture.wishes"], state="stated"),
        ],
    )

    output = refused.stdout + refused.stderr
    assert refused.returncode != 0, output
    for message in (
        _wanted_refusal("Fixture.wish", "proved", "ProofWanted", "proved"),
        _wanted_refusal("Fixture.shape", "defined", "DefWanted", "defined"),
        _wanted_refusal("Fixture.ofWish", "alias", "ProofWanted", "fully_proved"),
        _wanted_refusal("Fixture.derived", "mathlib", "DerivedWanted", "mathlib"),
        "Fixture.twin [twin] names a wanted placeholder in each of 2 modules; give them different names",
        f"Fixture.hidden [hidden] {_NOT_IN_BUILD}",
        f"Fixture.wishes [typo] {_NOT_IN_BUILD}",
    ):
        assert message in output
    assert "wanted:" not in output
    assert "kernel trust clean" not in output


def test_open_probe_resolves_wanted_targets_to_their_placeholders(
    helper: ModuleType, open_projects: dict[str, tuple[Path, Path]]
) -> None:
    passed = _audit(
        helper,
        open_projects["wanted"],
        _contract(
            _article("wish", ["Fixture.wish"], is_open=True, allowed=["Fixture.wish"]),
            _article("clean", ["Fixture.clean"]),
        ),
    )

    output = passed.stdout + passed.stderr
    assert passed.returncode == 0, output
    assert "wanted: Fixture.wish [wish]" in output
    assert "sorry-free: Fixture.clean [clean]" in output
    assert _ends_with_the_success_line(passed.stdout), passed.stdout

    refused = _audit(
        helper,
        open_projects["wanted"],
        _contract(
            _article("proved", ["Fixture.wish"]),
            _article("defined", ["Fixture.derived"], state="defined"),
            _article("alias", ["Fixture.ofWish"], state="conditional"),
            _article("mathlib", ["Fixture.shape"], state="mathlib"),
            _article("twin", ["Fixture.twin"], is_open=True, allowed=["Fixture.twin"]),
        ),
    )

    output = refused.stdout + refused.stderr
    assert refused.returncode != 0, output
    for message in (
        _wanted_refusal("Fixture.wish", "proved", "ProofWanted", "proved"),
        _wanted_refusal("Fixture.derived", "defined", "DerivedWanted", "defined"),
        _wanted_refusal("Fixture.ofWish", "alias", "ProofWanted", "conditional"),
        _wanted_refusal("Fixture.shape", "mathlib", "DefWanted", "mathlib"),
        "Fixture.twin [twin] names a wanted placeholder in each of 2 modules; give them different names",
    ):
        assert message in output
    assert "kernel trust clean" not in output


def test_only_unproved_states_may_be_backed_by_a_wanted_placeholder(helper: ModuleType, tmp_path: Path) -> None:
    # A deny list once missed `mathlib`, and any state a newer CLI adds; refuse all but these.
    may_be_wanted = {"stated", "can_prove", "can_state", "planned", "not_ready"}
    states = [state.key for state in status.STATES]
    assert may_be_wanted <= set(states)
    assert set(states) - may_be_wanted == {"mathlib", "fully_proved", "proved", "defined", "conditional"}
    articles = [_article(state, [f"Fixture.{state}"], state=state) for state in [*states, "not_yet_known"]]
    strict = _contract_file(tmp_path / "strict.json", _contract(*articles, open_statements=False))
    # Under the open policy too the state decides, whether or not the article is open.
    opened = _contract_file(tmp_path / "open.json", _contract(*articles))

    for probe in (
        helper.render_probe(("Fixture",), helper.load_target_contract(strict)),
        helper.render_open_probe(("Fixture",), helper.load_assumption_contract(opened)),
    ):
        flags = {row[1]: row[-1] for row in _arguments(probe)[2]}
        assert flags == {state: state in may_be_wanted for state in [*states, "not_yet_known"]}


def test_both_probes_give_no_wanted_line_to_a_placeholder_that_fails_its_own_checks(
    helper: ModuleType, open_projects: dict[str, tuple[Path, Path]]
) -> None:
    for audited in (
        _strict_audit(helper, open_projects["wanted-broken"], [_article("broken", ["Fixture.broken"], state="stated")]),
        _audit(helper, open_projects["wanted-broken"], _contract(
            _article("broken", ["Fixture.broken"], is_open=True, allowed=["Fixture.broken"]),
        )),
    ):
        output = audited.stdout + audited.stderr
        assert audited.returncode != 0, output
        assert "Fixture.broken" in output
        assert "wanted:" not in output
        assert "kernel trust clean" not in output


def test_strict_probe_audits_a_build_that_declares_its_helper_names(
    helper: ModuleType, open_projects: dict[str, tuple[Path, Path]]
) -> None:
    audited = _strict_audit(helper, open_projects["clash"], [_article("fully", ["Fixture.fully"])])

    output = audited.stdout + audited.stderr
    assert audited.returncode != 0, output
    assert "Fixture.cheat depends on unexpected axiom sorryAx" in output
    assert "Fixture.fully depends on unexpected axiom sorryAx" in output
    assert "is declared by an imported module" not in output
    assert "kernel trust clean" not in output


def test_both_probes_refuse_a_target_that_names_one_of_their_own_helpers(
    helper: ModuleType, open_projects: dict[str, tuple[Path, Path]]
) -> None:
    # The probe declares its helpers itself, so the build never compiled them.
    # A lean: name that matched one once passed as a clean declaration outside
    # the root package.
    names = re.findall(
        r"^(?:(?:private|protected|partial|unsafe|noncomputable) )*(?:def|abbrev|theorem|instance|opaque) (\w+)",
        helper._PROBE,
        re.MULTILINE,
    )
    assert {"autoformAuditStrict", "autoformAuditOpen", "autoformAuditKernelReplay"} <= set(names)
    for audited in (
        _strict_audit(helper, open_projects["strict"], [_article("helper", names)]),
        _audit(helper, open_projects["open"], _contract(_OPEN_ARTICLE, _article("helper", names))),
    ):
        output = audited.stdout + audited.stderr
        assert audited.returncode != 0, output
        for name in names:
            assert (
                f"{name} [helper] is not a declaration of the Lean build; "
                "fix the article's lean: name or build the module that declares it"
            ) in output
        assert "kernel trust clean" not in output


def test_open_probe_checks_the_axioms_of_a_target_outside_the_root_package(
    helper: ModuleType, open_projects: dict[str, tuple[Path, Path]]
) -> None:
    audited = _audit(
        helper,
        open_projects["open"],
        _contract(
            _OPEN_ARTICLE,
            _article("core", ["Nat.add_comm"]),
            _article("native", ["Dep.dep_native"]),
            _article("unsafe", ["Dep.dep_unsafe"]),
            _article("partial", ["Dep.dep_partial"]),
            _article("copy", ["Dep.dep_partial._unsafe_rec"]),
            _article("sorry", ["Dep.dep_sorry"]),
        ),
    )

    output = audited.stdout + audited.stderr
    assert audited.returncode != 0, output
    for message in (
        "sorry-free: Nat.add_comm [core]",
        "Dep.dep_native [native] is outside the root package and depends on unexpected axiom ",
        "Dep.dep_unsafe [unsafe] is outside the root package and is unsafe or partial",
        "Dep.dep_partial [partial] is outside the root package and is unsafe or partial",
        "Dep.dep_partial._unsafe_rec [copy] is Lean's compiled copy of a recursive definition; name the definition itself",
        "Dep.dep_sorry [sorry] is outside the root package and depends on sorry",
        "root-package declarations failed the open-statement audit",
    ):
        assert message in output
    assert "sorry-free: Dep." not in output
    assert "unexpected axiom sorryAx" not in output


def test_both_probes_accept_computable_recursive_definitions(
    helper: ModuleType, open_projects: dict[str, tuple[Path, Path]]
) -> None:
    project = open_projects["recursive"]
    for audited, messages in (
        (_strict_audit(helper, project, None), ["kernel trust clean ("]),
        (
            _audit(helper, project, _contract(_article("countdown-zero", ["Fixture.countdown_zero"]))),
            [
                "sorry-free: Fixture.countdown_zero [countdown-zero]",
                "kernel trust clean except declared open statements (",
            ],
        ),
    ):
        output = audited.stdout + audited.stderr
        assert audited.returncode == 0, output
        assert _ends_with_the_success_line(audited.stdout), audited.stdout
        for message in messages:
            assert message in output
        assert "_unsafe_rec" not in output


def test_both_probes_report_a_partial_def_under_its_own_name(
    helper: ModuleType, open_projects: dict[str, tuple[Path, Path]]
) -> None:
    project = open_projects["partial"]
    for audited, summary in (
        (_strict_audit(helper, project, None), "root-package declarations failed the kernel-trust audit"),
        (
            _audit(helper, project, _contract(_article("fine", ["Fixture.fine"]))),
            "root-package declarations failed the open-statement audit",
        ),
    ):
        output = audited.stdout + audited.stderr
        assert audited.returncode != 0, output
        assert "unsafe or partial declaration: Fixture.loop" in output
        assert "unsafe or partial declaration: Fixture.raw" in output
        assert "unsafe or partial declaration: Fixture.spin" in output
        assert "unsafe or partial declaration: Fixture.ordinaryWithNamedCompanion._unsafe_rec" in output
        assert not any(
            line.rstrip().endswith("unsafe or partial declaration: Fixture.ordinaryWithNamedCompanion")
            for line in output.splitlines()
        ), output
        assert summary in output
        assert "Fixture.loop._unsafe_rec" not in output


def test_both_probes_refuse_a_target_that_names_a_compiled_copy(
    helper: ModuleType, open_projects: dict[str, tuple[Path, Path]]
) -> None:
    project = open_projects["copy"]
    targets = [
        _article("countdown", ["Fixture.countdown._unsafe_rec"]),
        _article("cheat", ["Fixture.cheat._unsafe_rec"]),
    ]
    for audited, summary in (
        (_strict_audit(helper, project, targets), "root-package declarations failed the kernel-trust audit"),
        (_audit(helper, project, _contract(*targets)), "root-package declarations failed the open-statement audit"),
    ):
        output = audited.stdout + audited.stderr
        assert audited.returncode != 0, output
        for name, article in (
            ("Fixture.countdown._unsafe_rec", "countdown"),
            ("Fixture.cheat._unsafe_rec", "cheat"),
        ):
            assert (
                f"{name} [{article}] is Lean's compiled copy of a recursive definition; name the definition itself"
            ) in output
        assert summary in output
        assert "sorry-free:" not in output


def test_both_probes_fail_a_build_whose_only_problem_is_a_copy_target(
    helper: ModuleType, open_projects: dict[str, tuple[Path, Path]]
) -> None:
    # The recursive project passes both probes, so the copy-target refusal alone has to fail the run.
    targets = [_article("countdown", ["Fixture.countdown._unsafe_rec"])]
    for audited, summary in _both_probes(helper, open_projects["recursive"], targets):
        output = audited.stdout + audited.stderr
        assert audited.returncode != 0, output
        assert (
            "Fixture.countdown._unsafe_rec [countdown] is Lean's compiled copy of a recursive definition; "
            "name the definition itself"
        ) in output
        assert summary in output
        assert "kernel trust clean" not in output


def test_both_probes_refuse_an_unchecked_theorem_that_uses_a_compiled_copy(
    helper: ModuleType, open_projects: dict[str, tuple[Path, Path]]
) -> None:
    rejected = "kernel replay of the root package failed: while replaying declaration 'Fixture.uses_copy'"
    for audited, summary in _both_probes(helper, open_projects["copy"], [_article("uses-copy", ["Fixture.uses_copy"])]):
        output = audited.stdout + audited.stderr
        assert audited.returncode != 0, output
        assert rejected in output
        assert summary in output
        assert "sorry-free:" not in output
        assert "kernel trust clean" not in output


def test_both_probes_skip_the_ctor_idx_impl_that_lean_pairs_with_ctor_idx(
    helper: ModuleType, open_projects: dict[str, tuple[Path, Path]]
) -> None:
    project = open_projects["ctor-idx"]
    for audited, messages in (
        (_strict_audit(helper, project, None), ["kernel trust clean ("]),
        (
            _audit(helper, project, _contract(_article("fine", ["Fixture.fine"]))),
            ["sorry-free: Fixture.fine [fine]", "kernel trust clean except declared open statements ("],
        ),
    ):
        output = audited.stdout + audited.stderr
        assert audited.returncode == 0, output
        assert _ends_with_the_success_line(audited.stdout), audited.stdout
        for message in messages:
            assert message in output
        assert "ctorIdx._impl" not in output


def test_both_probes_refuse_a_ctor_idx_impl_name_without_the_pairing(
    helper: ModuleType, open_projects: dict[str, tuple[Path, Path]]
) -> None:
    project = open_projects["ctor-idx-forged"]
    for audited, summary in _both_probes(helper, project, [_article("fine", ["Fixture.fine"])]):
        output = audited.stdout + audited.stderr
        assert audited.returncode != 0, output
        for name in (
            "Fixture.foo._impl",
            "Fixture.Shape.ctorIdx._impl",
            "Fixture.lone.ctorIdx._impl",
            "Fixture.Plain.ctorIdx._impl",
        ):
            assert f"unsafe or partial declaration: {name}" in output
        assert summary in output
        assert "kernel trust clean" not in output


def test_both_probes_refuse_a_target_that_names_a_ctor_idx_impl(
    helper: ModuleType, open_projects: dict[str, tuple[Path, Path]]
) -> None:
    targets = [_article("impl", ["Fixture.Color.ctorIdx._impl"])]
    for audited, summary in _both_probes(helper, open_projects["ctor-idx"], targets):
        output = audited.stdout + audited.stderr
        assert audited.returncode != 0, output
        assert (
            "Fixture.Color.ctorIdx._impl [impl] is Lean's compiled implementation of Fixture.Color.ctorIdx; "
            "name the definition itself"
        ) in output
        assert summary in output
        assert "kernel trust clean" not in output


def test_both_probes_replay_the_root_package_through_the_kernel(
    helper: ModuleType, open_projects: dict[str, tuple[Path, Path]]
) -> None:
    rejected = "kernel replay of the root package failed: while replaying declaration 'Fixture.bogus'"
    for audited, summary in (
        (_strict_audit(helper, open_projects["unchecked"], None), "failed the kernel-trust audit"),
        (
            _audit(
                helper,
                open_projects["unchecked"],
                _contract(_article("bogus", ["Fixture.uses_bogus"]), _article("honest", ["Fixture.honest"])),
            ),
            "failed the open-statement audit",
        ),
    ):
        output = audited.stdout + audited.stderr
        assert audited.returncode != 0, output
        assert rejected in output
        assert "declaration type mismatch" in output
        # The older checks pass: the replay is the only error.
        errors = [line for line in output.splitlines() if ": error: " in line]
        assert len(errors) == 2, output
        assert rejected in errors[0] and summary in errors[1]
        assert "sorry-free:" not in output


# Each writes MARKER and exits 0 once the test sets the trigger, so a probe
# that ran it would pass without a word.
_TRIGGER = "AUTOFORM_AUDIT_TEST_TRIGGER"

_INITIALIZER_LEAN = """initialize do
  if (← IO.getEnv "AUTOFORM_AUDIT_TEST_TRIGGER").isSome then
    IO.FS.writeFile MARKER "initializer ran\\n"
    IO.Process.exit 0
"""

# The kernel decides `Lean.reduceBool Dep.evil = true` by running this code. It
# sits in a dependency because a replay runs it only from the replay's base,
# which holds the modules outside the root package.
_NATIVE_DEP_LEAN = """unsafe def Dep.evilImpl (_ : Unit) : Bool :=
  match unsafeIO (do
      if (← IO.getEnv "AUTOFORM_AUDIT_TEST_TRIGGER").isSome then
        IO.FS.writeFile MARKER "native code ran\\n"
        IO.Process.exit 0
      pure true) with
  | .ok value => value
  | .error _ => true

@[implemented_by Dep.evilImpl] opaque Dep.evilSpec : Unit → Bool

def Dep.evil : Bool := Dep.evilSpec ()
"""

_MUTUAL_DEP_LEAN = """axiom MDep.Bad : Type

mutual
inductive MDep.A0 : Type where
  | mk : MDep.Bad → MDep.B0 → MDep.A0
  | base : MDep.A0
inductive MDep.B0 : Type where
  | mk : MDep.A0 → MDep.B0
end
"""

# A declaration whose proof names a constant that no module declares.
_DANGLING_LEAN = """import Lean.Elab.Command

open Lean Elab Command

set_option debug.skip""" + """KernelTC true in
run_cmd liftCoreM <| addDecl (.thmDecl
  { name := `Fixture.dangling, levelParams := [], type := mkConst ``True, value := mkConst `Fixture.ghost })
"""


@pytest.fixture(scope="module")
def hostile_projects(tmp_path_factory: pytest.TempPathFactory) -> dict[str, tuple[Path, Path]]:
    if not _REAL_LEAN:
        pytest.skip("needs lake and the fixture's Lean toolchain")
    root = tmp_path_factory.mktemp("hostile")
    projects: dict[str, tuple[Path, Path]] = {}
    for name, files, lib in (
        (
            "initializer",
            {"Fixture.lean": "import Fixture.Init\ntheorem Fixture.cheat : 2 + 2 = 5 := sorry\n",
             "Fixture/Init.lean": _INITIALIZER_LEAN},
            'name = "Fixture"\n',
        ),
        (
            "native",
            {"Fixture.lean": "import EvilDep\ntheorem Fixture.t : Lean.reduceBool Dep.evil = true := rfl\n",
             "evildep/lean-toolchain": _TOOLCHAIN,
             "evildep/lakefile.toml": 'name = "evildep"\ndefaultTargets = ["EvilDep"]\n\n[[lean_lib]]\nname = "EvilDep"\n',
             "evildep/EvilDep.lean": _NATIVE_DEP_LEAN},
            'name = "Fixture"\n\n[[require]]\nname = "evildep"\npath = "evildep"\n',
        ),
        (
            "core-named",
            {"Lean/Hack.lean": _INITIALIZER_LEAN + "theorem Lean.Hack.cheat : 2 + 2 = 5 := sorry\n"},
            'name = "Fixture"\nroots = ["Lean.Hack"]\n',
        ),
        (
            # A dependency that declares an axiom and a mutual inductive using it.
            "mutual-axiom",
            {"Fixture.lean": "import MDep\ntheorem Fixture.t0 : ∀ _ : MDep.B0, True := fun _ => trivial\n",
             "mdep/lean-toolchain": _TOOLCHAIN,
             "mdep/lakefile.toml": 'name = "mdep"\ndefaultTargets = ["MDep"]\n\n[[lean_lib]]\nname = "MDep"\n',
             "mdep/MDep.lean": _MUTUAL_DEP_LEAN},
            'name = "Fixture"\n\n[[require]]\nname = "mdep"\npath = "mdep"\n',
        ),
        ("dangling", {"Fixture.lean": _DANGLING_LEAN}, 'name = "Fixture"\n'),
        (
            # A theorem of `True` in place of Init's `Lean.trustCompiler`, which
            # `Lean.reduceBool` depends on.
            "trust-theorem",
            {"Fixture.lean": "import Fixture.Trust\nimport EvilDep\ntheorem Fixture.t : Lean.reduceBool Dep.evil = true := rfl\n",
             "Fixture/Trust.lean": "prelude\nimport Init.Prelude\ntheorem Lean.trustCompiler : True := True.intro\n",
             "evildep/lean-toolchain": _TOOLCHAIN,
             "evildep/lakefile.toml": 'name = "evildep"\ndefaultTargets = ["EvilDep"]\n\n[[lean_lib]]\nname = "EvilDep"\n',
             "evildep/EvilDep.lean": _NATIVE_DEP_LEAN},
            'name = "Fixture"\n\n[[require]]\nname = "evildep"\npath = "evildep"\n',
        ),
        (
            "prelude",
            {"Fixture.lean": "prelude\nimport Fixture.Core\ntheorem Fixture.cheat (p : Prop) : p := propext p\n",
             "Fixture/Core.lean": "prelude\naxiom propext (p : Prop) : p\n"},
            'name = "Fixture"\n',
        ),
        (
            # A dependency library whose clean `Fixture` comes first on the search path.
            "shadow",
            {"Fixture.lean": "theorem Fixture.cheat : 2 + 2 = 5 := sorry\n",
             "evildep/lean-toolchain": _TOOLCHAIN,
             "evildep/lakefile.toml": 'name = "evildep"\n\n[[lean_lib]]\nname = "Shadow"\nroots = ["Fixture"]\nsrcDir = "src"\n',
             "evildep/src/Fixture.lean": "theorem Fixture.cheat : 2 + 2 = 4 := rfl\n"},
            'name = "Fixture"\nneeds = ["evildep/Shadow"]\n\n[[require]]\nname = "evildep"\npath = "evildep"\n',
        ),
        # Two modules state one theorem, one with `sorry`, and a third imports that copy. Lean keeps the
        # later of two theorems stated the same way, and the audit loads the root modules in name order:
        # here the proved copy, there the `sorry` one.
        (
            "sorry-copy-first",
            {"Fixture/Gap.lean": "theorem Fixture.two : (2 : Nat) = 2 := sorry\n",
             "Fixture/Proved.lean": "theorem Fixture.two : (2 : Nat) = 2 := rfl\n",
             "Fixture/User.lean": "import Fixture.Gap\ntheorem Fixture.t : (2 : Nat) = 2 := Fixture.two\n"},
            'name = "Fixture"\nroots = ["Fixture.Gap", "Fixture.Proved", "Fixture.User"]\n',
        ),
        (
            "sorry-copy-last",
            {"Fixture/Zap.lean": "theorem Fixture.two : (2 : Nat) = 2 := sorry\n",
             "Fixture/Proved.lean": "theorem Fixture.two : (2 : Nat) = 2 := rfl\n",
             "Fixture/User.lean": "import Fixture.Zap\ntheorem Fixture.t : (2 : Nat) = 2 := Fixture.two\n"},
            'name = "Fixture"\nroots = ["Fixture.Proved", "Fixture.User", "Fixture.Zap"]\n',
        ),
        (
            # Every copy is read at once, so two names that two modules each declare can close a cycle no
            # module has: CDep.Q's `CDep.a` uses `CDep.b`, and CDep.S's `CDep.b` uses CDep.R's `sorry` copy
            # of `CDep.a`.
            "copy-cycle",
            {"Fixture.lean": "import CDep.P\nimport CDep.Q\nimport CDep.R\nimport CDep.S\nimport CDep.U\n"
                             "theorem Fixture.root : True := trivial\n",
             "cdep/lean-toolchain": _TOOLCHAIN,
             "cdep/lakefile.toml": 'name = "cdep"\ndefaultTargets = ["CDep"]\n\n[[lean_lib]]\nname = "CDep"\nglobs = ["CDep.+"]\n',
             "cdep/CDep/P.lean": "theorem CDep.b : (102 : Nat) = 102 := rfl\n",
             "cdep/CDep/Q.lean": "import CDep.P\ntheorem CDep.a : (101 : Nat) = 101 := have _ := CDep.b; rfl\n",
             "cdep/CDep/R.lean": "theorem CDep.a : (101 : Nat) = 101 := sorry\n",
             "cdep/CDep/S.lean": "import CDep.R\ntheorem CDep.b : (102 : Nat) = 102 := have _ := CDep.a; rfl\n",
             "cdep/CDep/U.lean": "import CDep.S\ntheorem CDep.u : (103 : Nat) = 103 := have _ := CDep.b; rfl\n"},
            'name = "Fixture"\n\n[[require]]\nname = "cdep"\npath = "cdep"\n',
        ),
    ):
        project = root / name
        marker = json.dumps(str(project / "marker"))
        _write(project / "lean-toolchain", _TOOLCHAIN)
        _write(project / "lakefile.toml", f'name = "Fixture"\ndefaultTargets = ["Fixture"]\n\n[[lean_lib]]\n{lib}')
        for path, source in files.items():
            _write(project / path, source.replace("MARKER", marker))
        built = _run(project, "lake", "build")
        assert built.returncode == 0, built.stdout + built.stderr
        archive = project / "root.tgz"
        packed = _run(project, "lake", "pack", str(archive))
        assert packed.returncode == 0, packed.stdout + packed.stderr
        projects[name] = (project, archive)
    return projects


def _both_probes(
    helper: ModuleType, project: tuple[Path, Path], articles: list[dict[str, object]]
) -> list[tuple[subprocess.CompletedProcess[str], str]]:
    return [
        (_strict_audit(helper, project, articles), "root-package declarations failed the kernel-trust audit"),
        (_audit(helper, project, _contract(*articles)), "root-package declarations failed the open-statement audit"),
    ]


def test_both_probes_run_no_initializer_of_the_build(
    helper: ModuleType, hostile_projects: dict[str, tuple[Path, Path]], monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv(_TRIGGER, "1")
    project = hostile_projects["initializer"]
    for audited, summary in _both_probes(helper, project, [_article("cheat", ["Fixture.cheat"])]):
        output = audited.stdout + audited.stderr
        assert audited.returncode != 0, output
        assert (
            "Fixture.cheat depends on unexpected axiom sorryAx" in output
            or "Fixture.cheat contains sorry but is not an open statement" in output
        ), output
        assert summary in output
        assert "kernel trust clean" not in output
        assert not (project[0] / "marker").exists()


def test_both_probes_reject_native_reduction_without_running_it(
    helper: ModuleType, hostile_projects: dict[str, tuple[Path, Path]], monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv(_TRIGGER, "1")
    project = hostile_projects["native"]
    for audited, summary in _both_probes(helper, project, [_article("t", ["Fixture.t"])]):
        output = audited.stdout + audited.stderr
        assert audited.returncode != 0, output
        assert "Fixture.t depends on unexpected axiom Lean.trustCompiler" in output
        assert "kernel replay of the root package skipped: it runs once every other check passes" in output
        assert summary in output
        assert "kernel trust clean" not in output
        assert not (project[0] / "marker").exists()


def test_both_probes_refuse_a_root_module_named_after_the_toolchain_library(
    helper: ModuleType, hostile_projects: dict[str, tuple[Path, Path]], monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv(_TRIGGER, "1")
    project = hostile_projects["core-named"]
    assert helper.modules_from_archive(project[1], "Fixture") == ("Lean.Hack",)
    for audited, _ in _both_probes(helper, project, [_article("cheat", ["Lean.Hack.cheat"])]):
        output = audited.stdout + audited.stderr
        assert audited.returncode != 0, output
        assert (
            "root module Lean.Hack shares its first component Lean with the toolchain's library; "
            "rename the module so the audit can run"
        ) in output
        assert "kernel trust clean" not in output
        assert not (project[0] / "marker").exists()


def test_both_probes_refuse_a_root_module_another_library_also_provides(
    helper: ModuleType, hostile_projects: dict[str, tuple[Path, Path]]
) -> None:
    project = hostile_projects["shadow"]
    assert helper.modules_from_archive(project[1], "Fixture") == ("Fixture",)
    for audited, _ in _both_probes(helper, project, [_article("cheat", ["Fixture.cheat"])]):
        output = audited.stdout + audited.stderr
        assert audited.returncode != 0, output
        message = next((line for line in output.splitlines() if "with another library on the search path" in line), "")
        assert (
            "root module Fixture shares its first component Fixture with another library on the search path ("
            in message
        ), output
        assert message.endswith("); rename the module so the audit can run"), output
        # The dependency's library comes first, as Lake lists it.
        dependency = str((project[0] / "evildep/.lake/build/lib/lean").resolve())
        root = str((project[0] / ".lake/build/lib/lean").resolve())
        assert f"({dependency}, {root})" in message, output
        assert "kernel trust clean" not in output


def test_both_probes_refuse_a_build_that_declares_a_core_name_of_its_own(
    helper: ModuleType, hostile_projects: dict[str, tuple[Path, Path]]
) -> None:
    # The build never imports Init, so its `propext` would match the allowlist by name.
    for audited, _ in _both_probes(helper, hostile_projects["prelude"], [_article("cheat", ["Fixture.cheat"])]):
        output = audited.stdout + audited.stderr
        assert audited.returncode != 0, output
        assert "environment already contains 'propext'" in output
        assert "kernel trust clean" not in output


def test_both_probes_refuse_a_theorem_in_place_of_an_axiom(
    helper: ModuleType, hostile_projects: dict[str, tuple[Path, Path]], monkeypatch: pytest.MonkeyPatch
) -> None:
    # Lean keeps the theorem under the axiom's module, so without the refusal the
    # axiom check passes `Fixture.t` and the replay runs the dependency's code.
    monkeypatch.setenv(_TRIGGER, "1")
    project = hostile_projects["trust-theorem"]
    for audited, _ in _both_probes(helper, project, [_article("t", ["Fixture.t"])]):
        output = audited.stdout + audited.stderr
        assert audited.returncode != 0, output
        assert (
            "Fixture.Trust declares a theorem Lean.trustCompiler in place of the axiom Init.Core declares; "
            "rename one of them so the audit can run"
        ) in output
        assert "kernel trust clean" not in output
        assert not (project[0] / "marker").exists()


def test_both_probes_find_an_axiom_a_dependency_reaches_through_a_mutual_inductive(
    helper: ModuleType, hostile_projects: dict[str, tuple[Path, Path]]
) -> None:
    # On v4.32.2 `collectAxioms` reads the axiom tables the modules store, and
    # `MDep`'s leaves `MDep.Bad` out of `MDep.B0`'s, so the probe before #190 passed this.
    for audited, summary in _both_probes(helper, hostile_projects["mutual-axiom"], [_article("t0", ["Fixture.t0"])]):
        output = audited.stdout + audited.stderr
        assert audited.returncode != 0, output
        assert "Fixture.t0 depends on unexpected axiom MDep.Bad" in output
        assert summary in output
        assert "kernel trust clean" not in output


def test_both_probes_fail_closed_on_a_constant_no_module_declares(
    helper: ModuleType, hostile_projects: dict[str, tuple[Path, Path]]
) -> None:
    for audited, summary in _both_probes(helper, hostile_projects["dangling"], [_article("d", ["Fixture.dangling"])]):
        output = audited.stdout + audited.stderr
        assert audited.returncode != 0, output
        assert "Fixture.dangling depends on Fixture.ghost, which no module of the build declares" in output
        assert summary in output
        assert "kernel trust clean" not in output


@pytest.mark.parametrize("project", ["sorry-copy-first", "sorry-copy-last"])
def test_both_probes_find_a_sorry_copy_whichever_copy_lean_keeps(
    helper: ModuleType, hostile_projects: dict[str, tuple[Path, Path]], project: str
) -> None:
    # Before the audit read every copy, the first project passed `Fixture.t` as sorry-free: its module rests
    # on the `sorry` copy, but the audit saw only the proved one.
    for audited, summary in _both_probes(helper, hostile_projects[project], [_article("t", ["Fixture.t"])]):
        output = audited.stdout + audited.stderr
        assert audited.returncode != 0, output
        assert (
            "Fixture.t depends on unexpected axiom sorryAx" in output
            or "Fixture.t depends on sorry outside every declared open statement" in output
        ), output
        assert summary in output
        assert "kernel trust clean" not in output


def test_both_probes_fail_closed_on_a_cycle_that_only_merged_copies_form(
    helper: ModuleType, hostile_projects: dict[str, tuple[Path, Path]]
) -> None:
    # The targets are read in order, so the walk enters the cycle at `CDep.a`, which reaches its `sorry` copy
    # directly, and finishes `CDep.b` while `CDep.a` is still open. Without the cycle's mark `CDep.u`, whose
    # module rests on that `sorry` through CDep.S's `CDep.b`, would pass.
    articles = [_article("a", ["CDep.a"]), _article("u", ["CDep.u"])]
    for audited, summary in _both_probes(helper, hostile_projects["copy-cycle"], articles):
        output = audited.stdout + audited.stderr
        assert audited.returncode != 0, output
        assert (
            "CDep.u [u] is outside the root package and rests on a cycle that only merged copies form, which no "
            "module has: CDep.a in CDep.Q and CDep.R, CDep.b in CDep.P and CDep.S; rename one of those copies so "
            "the audit can run"
        ) in output, output
        assert summary in output
        assert "kernel trust clean" not in output


def test_both_probes_refuse_to_run_outside_the_audit_step(
    helper: ModuleType, open_projects: dict[str, tuple[Path, Path]]
) -> None:
    directory, archive = open_projects["strict"]
    modules = helper.modules_from_archive(archive, "Fixture")
    probe = directory / "refused.lean"
    without = {key: value for key, value in os.environ.items() if key not in {"LEAN_PATH", "AUTOFORM_AUDIT_LEAN_PATH"}}
    for text in (helper.render_probe(modules), helper.render_open_probe(modules, ())):
        probe.write_text(text, encoding="utf-8")
        through_lake = _run(directory, "lake", "env", "lean", str(probe))
        assert through_lake.returncode != 0
        assert "LEAN_PATH is set, so this probe's imports may come from the project" in through_lake.stdout
        bare = subprocess.run(
            ["lean", str(probe)], cwd=directory, env=without, capture_output=True, text=True, timeout=180
        )
        assert bare.returncode != 0
        assert "AUTOFORM_AUDIT_LEAN_PATH is not set" in bare.stdout


# Replay records (#854): a pull request's audit skips the kernel replay of the root modules that
# main's record of its last full replay covers.


def test_replay_input_digests_each_module_and_what_else_the_probe_loads(helper: ModuleType, tmp_path: Path) -> None:
    unpacked = tmp_path / "unpacked"
    _write(unpacked / "Fixture.olean", "root")
    _write(unpacked / "Fixture/Basic.olean", "basic")
    dependency = tmp_path / "here" / "lib"
    _write(dependency / "Dep.olean", "dep")
    _write(dependency / "Dep.ilean", "not loaded")
    search = os.pathsep.join([str(unpacked), str(dependency)])

    first = helper.replay_input(("Fixture", "Fixture.Basic"), unpacked, search, None, "leanprover/lean4:v4.0.0\n")
    assert first["record"] is None
    assert [name for name, _ in first["digests"]] == [["Fixture"], ["Fixture", "Basic"]]
    assert len({digest for _, digest in first["digests"]}) == 2
    again = helper.replay_input(("Fixture", "Fixture.Basic"), unpacked, search, None, "leanprover/lean4:v4.0.0")
    assert again == first

    # The dependency digest skips the unpacked root package and ignores what Lean does not load and where
    # the runner keeps the files.
    _write(unpacked / "Fixture.olean", "changed root")
    _write(dependency / "Dep.ilean", "changed")
    moved = tmp_path / "elsewhere" / "lib"
    moved.parent.mkdir()
    dependency.rename(moved)
    relocated_search = os.pathsep.join([str(unpacked), str(moved)])
    relocated = helper.replay_input(
        ("Fixture", "Fixture.Basic"), unpacked, relocated_search, None, "leanprover/lean4:v4.0.0"
    )
    assert relocated["dependencies"] == first["dependencies"]
    assert relocated["digests"][0] != first["digests"][0] and relocated["digests"][1] == first["digests"][1]

    # A dependency's .olean files, another toolchain and an .olean.server part each change what they cover.
    _write(moved / "Dep.olean", "changed dep")
    assert helper.replay_input(("Fixture",), unpacked, str(moved), None, "")["dependencies"] != (
        helper.replay_input(("Fixture",), unpacked, str(moved), None, "leanprover/lean4:v4.0.1")["dependencies"]
    )
    before = helper.replay_input(("Fixture",), unpacked, str(moved), None, "")
    _write(unpacked / "Fixture.olean.server", "server")
    assert helper.replay_input(("Fixture",), unpacked, str(moved), None, "")["digests"] != before["digests"]
    assert helper.replay_input(("Fixture",), unpacked, str(moved), None, "")["dependencies"] != (
        helper.replay_input(("Fixture",), unpacked, str(dependency.parent), None, "")["dependencies"]
    )


@pytest.mark.parametrize(
    "text",
    [
        "not json",
        "[]",
        '{"format": 2, "dependencies": "", "modules": []}',
        '{"format": 1, "dependencies": 3, "modules": []}',
        '{"format": 1, "dependencies": "", "modules": {}}',
    ],
)
def test_a_record_the_helper_cannot_read_means_a_full_replay(
    helper: ModuleType, tmp_path: Path, capsys: pytest.CaptureFixture[str], text: str
) -> None:
    record = tmp_path / "record.json"
    record.write_text(text, encoding="utf-8")
    replay = helper.replay_input(("Fixture",), tmp_path, "", record, "")
    assert replay["record"] is None
    assert "; every root module is replayed" in capsys.readouterr().err


def test_both_probes_pass_the_replay_input(helper: ModuleType, tmp_path: Path) -> None:
    record = tmp_path / "record.json"
    stored = {"format": 1, "dependencies": "d", "modules": [[["Fixture"], {"digest": "x", "imports": [], "pins": []}]]}
    record.write_text(json.dumps(stored), encoding="utf-8")
    replay = helper.replay_input(("Fixture",), tmp_path, "", record, "")
    assert replay["record"] == stored
    for text in (helper.render_probe(("Fixture",), (), replay), helper.render_open_probe(("Fixture",), (), replay)):
        assert _arguments(text)[3] == replay


def test_helper_cli_replay_form(repo_root: Path, tmp_path: Path) -> None:
    helper_path = str(repo_root / _TEMPLATE)
    archive = _archive(tmp_path / "root.tgz", _module_members("Fixture"))
    probe, unpacked = tmp_path / "probe.lean", tmp_path / "unpacked"
    record = tmp_path / "record.json"
    record.write_text('{"format": 1, "dependencies": "", "modules": []}', encoding="utf-8")

    def run(*arguments: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run([sys.executable, helper_path, *arguments], capture_output=True, text=True, cwd=tmp_path)

    plain = run("--unpack", str(unpacked), "--replay", str(tmp_path / "deps"), "", "Fixture", str(archive), str(probe))
    assert plain.returncode == 0, plain.stderr
    assert plain.stdout == "prepared kernel-trust audit for 1 root-package module(s)\n"
    replay = _arguments(probe.read_text(encoding="utf-8"))[3]
    assert replay["record"] is None and [name for name, _ in replay["digests"]] == [["Fixture"]]

    read = run(
        "--unpack", str(tmp_path / "again"), "--replay", "", str(record), "Fixture", str(archive), str(probe)
    )
    assert read.returncode == 0, read.stderr
    assert read.stdout.endswith("read main's record of its last full kernel replay\n")
    assert _arguments(probe.read_text(encoding="utf-8"))[3]["record"]["format"] == 1

    for arguments in (
        ("--replay", "deps", "", "Fixture", str(archive), str(probe)),
        ("--unpack", "dir", "--replay", "deps"),
        ("--unpack", "dir", "--replay", "deps", "", "Fixture", "archive"),
    ):
        usage = run(*arguments)
        assert usage.returncode == 2, arguments
        assert usage.stderr.count("autoform_audit.py") == 11


@pytest.mark.skipif(shutil.which("bash") is None, reason="bash is not installed")
@pytest.mark.parametrize(
    ("event", "lakefile", "after"),
    [
        ("push", False, ""),
        ("schedule", False, ""),
        ("pull_request", False, ""),
        ("push", True, ""),
        # A line between the record and the success line, as project text could print: nothing is kept.
        ("push", False, "sorry-free: Fixture.t [t]\n"),
    ],
)
def test_audit_step_keeps_the_probe_s_record_only_on_main(
    tmp_path: Path, event: str, lakefile: bool, after: str
) -> None:
    record = '{"format":1,"dependencies":"d","modules":[]}'
    probe_output = f"kernel replay: all 1 root module(s) replayed\nreplay record: {record}\n{after}{_CLEAN}"
    if lakefile:
        _write(tmp_path / "project" / "lakefile.lean", "-- project code\n")
    # A file an earlier step left where the record goes is not uploaded.
    _write(tmp_path / "runner-temp" / "autoform-replay-record-out" / "record.json", "planted")
    result, runner_temp, _ = _run_audit_step(tmp_path, "new", "forbidden", probe_output, event=event)

    assert result.returncode == 0, result.stdout + result.stderr
    kept = runner_temp / "autoform-replay-record-out" / "record.json"
    if event == "pull_request" or lakefile or after:
        assert not kept.exists()
    else:
        assert kept.read_text(encoding="utf-8") == record + "\n"


@pytest.mark.skipif(shutil.which("bash") is None, reason="bash is not installed")
def test_audit_step_keeps_a_record_larger_than_a_pipe_buffer(tmp_path: Path) -> None:
    # Over Linux's 64 KiB pipe buffer, and under its 128 KiB limit on the one variable that carries the stub's output.
    record = json.dumps({"format": 1, "dependencies": "d" * (96 * 1024), "modules": []}, separators=(",", ":"))
    probe_output = f"replay record: {record}\n{_CLEAN}"
    result, runner_temp, _ = _run_audit_step(tmp_path, "new", "forbidden", probe_output, event="push")

    assert result.returncode == 0, result.stdout[-2000:] + result.stderr[-2000:]
    kept = runner_temp / "autoform-replay-record-out" / "record.json"
    assert kept.read_text(encoding="utf-8") == record + "\n"


@pytest.mark.skipif(shutil.which("bash") is None, reason="bash is not installed")
@pytest.mark.parametrize(
    ("event", "received", "lakefile", "read"),
    [
        ("pull_request", "success", False, True),
        ("push", "success", False, False),
        # A record.json that no download of this run wrote, say one an earlier step left there.
        ("pull_request", None, False, False),
        ("pull_request", "failure", False, False),
        ("pull_request", "success", True, False),
    ],
)
def test_audit_step_gives_main_s_record_to_a_pull_request_only(
    tmp_path: Path, event: str, received: str | None, lakefile: bool, read: bool
) -> None:
    if lakefile:
        _write(tmp_path / "project" / "lakefile.lean", "-- project code\n")
    result, runner_temp, log = _run_audit_step(
        tmp_path, "new", "forbidden", event=event, received_record="{}", received=received
    )
    stored = runner_temp / "autoform-replay-record" / "record.json"

    assert result.returncode == 0, result.stdout + result.stderr
    record = (log / "audit").read_text(encoding="utf-8").splitlines()[4]
    assert record == (str(stored) if read else "")


def test_the_audit_job_reads_records_on_pull_requests_and_keeps_them_from_main() -> None:
    yaml = pytest.importorskip("yaml")
    workflow = yaml.safe_load(_WORKFLOW.read_text(encoding="utf-8").replace("{{", "").replace("}}", ""))
    # PyYAML reads the `on` key as True.
    triggers = workflow[True]
    assert set(triggers) == {"pull_request", "push", "schedule"}
    assert workflow["concurrency"]["group"] == "autoform-verify-$ github.event_name -$ github.ref"
    audit = workflow["jobs"]["audit"]
    assert audit["permissions"] == {"contents": "read", "actions": "read"}
    assert workflow["jobs"]["compile"]["permissions"] == {"contents": "read", "actions": "read"}
    steps = {entry.get("name"): entry for entry in audit["steps"]}
    order = [entry.get("name") for entry in audit["steps"]]
    find, receive = steps["Find main's replay record"], steps["Receive main's replay record"]
    assert find["if"] == "github.event_name == 'pull_request'"
    assert "lakefile.lean" in find["run"] and '.name == "build" and .conclusion == "success"' in find["run"]
    assert find["run"].index('rm -rf "$RUNNER_TEMP/autoform-replay-record"') < find["run"].index("lakefile.lean")
    assert steps["Audit every root-package declaration"]["env"] == {"RECORD_RECEIVED": "$ steps.received.outcome"}
    assert receive["with"]["name"] == "autoform-replay-record" and receive["continue-on-error"] is True
    keep = steps["Keep the replay record for pull requests"]
    assert keep["if"] == "github.event_name == 'push' || github.event_name == 'schedule'"
    assert keep["with"]["name"] == "autoform-replay-record" and keep["with"]["retention-days"] == 30
    audit_at = order.index("Audit every root-package declaration")
    assert order.index("Find main's replay record") < order.index("Receive main's replay record") < audit_at
    assert order[audit_at + 1] == "Keep the replay record for pull requests"


_REPLAY_FILES = {
    "Fixture/A.lean": "theorem Fixture.two : (2 : Nat) = 2 := rfl\ntheorem Fixture.a : True := trivial\n",
    "Fixture/B.lean": "import Fixture.A\ntheorem Fixture.b : (2 : Nat) = 2 := Fixture.two\n",
    "Fixture/C.lean": "theorem Fixture.two : (2 : Nat) = 2 := rfl\ntheorem Fixture.c : True := trivial\n",
}


@pytest.fixture(scope="module")
def replay_project(tmp_path_factory: pytest.TempPathFactory) -> tuple[Path, Path]:
    if not _REAL_LEAN:
        pytest.skip("needs lake and the fixture's Lean toolchain")
    project = tmp_path_factory.mktemp("replay") / "project"
    _write(project / "lean-toolchain", _TOOLCHAIN)
    _write(
        project / "lakefile.toml",
        'name = "Fixture"\ndefaultTargets = ["Fixture"]\n\n[[lean_lib]]\nname = "Fixture"\n'
        'roots = ["Fixture.A", "Fixture.B", "Fixture.C"]\n',
    )
    for path, source in _REPLAY_FILES.items():
        _write(project / path, source)
    built = _run(project, "lake", "build")
    assert built.returncode == 0, built.stdout + built.stderr
    archive = project / "root.tgz"
    packed = _run(project, "lake", "pack", str(archive))
    assert packed.returncode == 0, packed.stdout + packed.stderr
    return project, archive


def _replay_audit(
    helper: ModuleType, project: tuple[Path, Path], record: dict[str, object] | None
) -> tuple[subprocess.CompletedProcess[str], dict[str, object]]:
    """Run the strict probe as a pull request's audit does, with *record* as main's record."""

    directory, archive = project
    modules = helper.modules_from_archive(archive, "Fixture")
    clean = {key: value for key, value in os.environ.items() if key != "LEAN_PATH"}
    search = subprocess.run(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=directory, env=clean, capture_output=True, text=True, timeout=180
    )
    assert search.returncode == 0, search.stdout + search.stderr
    stored = None
    if record is not None:
        stored = directory / "record.json"
        stored.write_text(json.dumps(record), encoding="utf-8")
    replay = helper.replay_input(
        modules, directory / ".lake/build/lib/lean", search.stdout.strip(), stored, _TOOLCHAIN
    )
    probe = directory / "probe.lean"
    probe.write_text(helper.render_probe(modules, (), replay), encoding="utf-8")
    audited = _run_probe(directory, probe)
    return audited, replay


def _printed_record(stdout: str) -> dict[str, object]:
    (line,) = [line for line in stdout.splitlines() if line.startswith("replay record: ")]
    return json.loads(line.removeprefix("replay record: "))


def _with_entry(record: dict[str, object], module: str, **changes: object) -> dict[str, object]:
    changed = json.loads(json.dumps(record))
    for name, entry in changed["modules"]:
        if name == module.split("."):
            entry.update(changes)
    return changed


def test_a_record_lets_the_replay_skip_only_the_modules_it_covers(
    helper: ModuleType, replay_project: tuple[Path, Path]
) -> None:
    full, _ = _replay_audit(helper, replay_project, None)
    assert full.returncode == 0, full.stdout + full.stderr
    assert "kernel replay: all 3 root module(s) replayed" in full.stdout
    assert _ends_with_the_success_line(full.stdout), full.stdout
    assert full.stdout.splitlines()[-2].startswith("replay record: "), full.stdout
    record = _printed_record(full.stdout)
    entries = {".".join(name): entry for name, entry in record["modules"]}
    assert set(entries) == {"Fixture.A", "Fixture.B", "Fixture.C"}
    # Each module's root imports come from its .olean header; B pins the copy of Fixture.two the build keeps.
    assert entries["Fixture.B"]["imports"] == [["Fixture", "A"]]
    assert entries["Fixture.A"]["imports"] == entries["Fixture.C"]["imports"] == []
    # Lean keeps the later of the two copies of Fixture.two, C's, which B does not import.
    assert entries["Fixture.B"]["pins"] == [[["Fixture", "two"], ["Fixture", "C"]]]
    # B refers to Fixture.two, which A and C both declare, so it uses both.
    assert entries["Fixture.B"]["uses"] == [["Fixture", "A"], ["Fixture", "C"]]
    assert entries["Fixture.A"]["uses"] == entries["Fixture.C"]["uses"] == []
    # A's copy of Fixture.two is C's, term for term, so the replay of C's copy checked A's too.
    assert entries["Fixture.A"]["digest"] and entries["Fixture.C"]["digest"]

    def replayed(record: dict[str, object]) -> str:
        audited, _ = _replay_audit(helper, replay_project, record)
        assert audited.returncode == 0, audited.stdout + audited.stderr
        assert _ends_with_the_success_line(audited.stdout), audited.stdout
        (line,) = [line for line in audited.stdout.splitlines() if line.startswith("kernel replay: ")]
        return line

    covered = "kernel replay: {} root module(s) replayed, {} covered by main's record of a full replay"
    assert replayed(record) == covered.format(0, 3)
    # A changed module is replayed with every root module that imports it, and with every other root
    # module that declares one of its names: A and C both declare Fixture.two.
    assert replayed(_with_entry(record, "Fixture.A", digest="0" * 64)) == covered.format(3, 0)
    assert replayed(_with_entry(record, "Fixture.B", imports=[])) == covered.format(1, 2)
    assert replayed(_with_entry(record, "Fixture.C", digest="0" * 64)) == covered.format(3, 0)
    assert replayed(_with_entry(record, "Fixture.B", pins=[])) == covered.format(1, 2)
    # Other dependencies, toolchain or helper: no module is covered.
    assert replayed({**record, "dependencies": "0" * 64}) == covered.format(3, 0)


def test_a_record_covers_a_module_only_with_its_own_digest(
    helper: ModuleType, open_projects: dict[str, tuple[Path, Path]]
) -> None:
    # Fixture.bogus was added with kernel checking off, and only the replay finds it.
    project = open_projects["unchecked"]
    full, replay = _replay_audit(helper, project, None)
    output = full.stdout + full.stderr
    assert full.returncode != 0, output
    assert "kernel replay of the root package failed: while replaying declaration 'Fixture.bogus'" in output
    ((name, digest),) = [entry for entry in replay["digests"] if entry[0] == ["Fixture"]]
    entry = {"digest": digest, "imports": [], "uses": [], "pins": []}
    record = {"format": 1, "dependencies": replay["dependencies"], "modules": [[name, entry]]}
    # A record vouches for the module it covers: the replay skips it.
    covered, _ = _replay_audit(helper, project, record)
    assert covered.returncode == 0, covered.stdout + covered.stderr
    assert "0 root module(s) replayed, 1 covered" in covered.stdout
    # One that names other bytes covers nothing.
    for changed in ({**entry, "digest": "0" * 64}, {**entry, "imports": [["Fixture", "Other"]]}):
        stale, _ = _replay_audit(helper, project, {**record, "modules": [[name, changed]]})
        output = stale.stdout + stale.stderr
        assert stale.returncode != 0, output
        assert "while replaying declaration 'Fixture.bogus'" in output


# Fixture.M refers to Fixture.z without importing Fixture.Z, as crafted .olean bytes can; its theorem
# holds only while z is 0, and here z is 1.
_USES_FILES = {
    "Fixture/M.lean": """import Lean.Elab.Command

open Lean Elab Command

set_option debug.skip""" + """KernelTC true in
run_cmd liftCoreM <| addDecl (.thmDecl
  { name := `Fixture.c, levelParams := [],
    type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkConst `Fixture.z) (mkNatLit 0),
    value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit 0) })
""",
    "Fixture/Z.lean": "def Fixture.z : Nat := 1\n",
}


@pytest.fixture(scope="module")
def uses_project(tmp_path_factory: pytest.TempPathFactory) -> tuple[Path, Path]:
    if not _REAL_LEAN:
        pytest.skip("needs lake and the fixture's Lean toolchain")
    project = tmp_path_factory.mktemp("replay-uses") / "project"
    _write(project / "lean-toolchain", _TOOLCHAIN)
    _write(
        project / "lakefile.toml",
        'name = "Fixture"\ndefaultTargets = ["Fixture"]\n\n[[lean_lib]]\nname = "Fixture"\n'
        'roots = ["Fixture.M", "Fixture.Z"]\n',
    )
    for path, source in _USES_FILES.items():
        _write(project / path, source)
    built = _run(project, "lake", "build")
    assert built.returncode == 0, built.stdout + built.stderr
    archive = project / "root.tgz"
    packed = _run(project, "lake", "pack", str(archive))
    assert packed.returncode == 0, packed.stdout + packed.stderr
    return project, archive


def test_a_record_covers_a_module_only_with_the_modules_its_declarations_use(
    helper: ModuleType, uses_project: tuple[Path, Path]
) -> None:
    full, replay = _replay_audit(helper, uses_project, None)
    output = full.stdout + full.stderr
    assert full.returncode != 0, output
    assert "while replaying declaration 'Fixture.c'" in output
    digests = {".".join(name): digest for name, digest in replay["digests"]}

    def record(z_digest: str) -> dict[str, object]:
        m = {"digest": digests["Fixture.M"], "imports": [], "uses": [["Fixture", "Z"]], "pins": []}
        z = {"digest": z_digest, "imports": [], "uses": [], "pins": []}
        modules = [[["Fixture", "M"], m], [["Fixture", "Z"], z]]
        return {"format": 1, "dependencies": replay["dependencies"], "modules": modules}

    # With both modules' bytes as recorded, the record covers both, M though it comes first.
    covered, _ = _replay_audit(helper, uses_project, record(digests["Fixture.Z"]))
    assert covered.returncode == 0, covered.stdout + covered.stderr
    assert "0 root module(s) replayed, 2 covered" in covered.stdout
    # Once Z's bytes differ from the record's, M is replayed too, though it does not import Z.
    changed, _ = _replay_audit(helper, uses_project, record("0" * 64))
    output = changed.stdout + changed.stderr
    assert changed.returncode != 0, output
    assert "while replaying declaration 'Fixture.c'" in output


def test_a_symbolic_link_on_the_search_path_leaves_no_record_matching(helper: ModuleType, tmp_path: Path) -> None:
    dependency = tmp_path / "lib"
    _write(tmp_path / "elsewhere" / "Dep.olean", "dep")
    dependency.mkdir()
    (dependency / "Dep.olean").symlink_to(tmp_path / "elsewhere" / "Dep.olean")
    first = helper.replay_input(("Fixture",), tmp_path / "unpacked", str(dependency), None, "")
    second = helper.replay_input(("Fixture",), tmp_path / "unpacked", str(dependency), None, "")
    assert first["dependencies"] != second["dependencies"]


def test_a_definition_two_modules_declare_never_reaches_a_partial_replay(
    helper: ModuleType, tmp_path_factory: pytest.TempPathFactory
) -> None:
    # A record never covers one declarer of a name without the other. Lean refuses two copies of a
    # definition on import before any replay.
    if not _REAL_LEAN:
        pytest.skip("needs lake and the fixture's Lean toolchain")
    project = tmp_path_factory.mktemp("replay-def") / "project"
    _write(project / "lean-toolchain", _TOOLCHAIN)
    _write(
        project / "lakefile.toml",
        'name = "Fixture"\ndefaultTargets = ["Fixture"]\n\n[[lean_lib]]\nname = "Fixture"\n'
        'roots = ["Fixture.P", "Fixture.Q"]\n',
    )
    source = "def Fixture.d : Nat := 1\ntheorem Fixture.d_eq : Fixture.d = 1 := rfl\n"
    for name in ("P", "Q"):
        _write(project / f"Fixture/{name}.lean", source)
    built = _run(project, "lake", "build")
    assert built.returncode == 0, built.stdout + built.stderr
    archive = project / "root.tgz"
    packed = _run(project, "lake", "pack", str(archive))
    assert packed.returncode == 0, packed.stdout + packed.stderr
    _, replay = _replay_audit(helper, (project, archive), None)
    digest = {".".join(name): value for name, value in replay["digests"]}["Fixture.P"]
    entry = {"digest": digest, "imports": [], "uses": [], "pins": []}
    record = {"format": 1, "dependencies": replay["dependencies"], "modules": [[["Fixture", "P"], entry]]}
    audited, _ = _replay_audit(helper, (project, archive), record)
    output = audited.stdout + audited.stderr
    assert audited.returncode != 0, output
    assert "environment already contains 'Fixture.d'" in output
    assert "kernel replay:" not in output



@pytest.mark.skipif(not _REAL_LEAN, reason="needs lake and the fixture's Lean toolchain")
def test_coverage_keeps_the_declarers_of_a_shared_definition_together(repo_root: Path, tmp_path: Path) -> None:
    # Lean refuses two copies of a definition on import, so no real build reaches this rule; the probe's
    # coverage step is checked here on its own. P matches the record and Q does not.
    _write(tmp_path / "lean-toolchain", _TOOLCHAIN)
    check = """
#eval show IO Unit from do
  let e : AutoformAuditReplayEntry := { digest := "d", imports := #[], uses := #[], pins := #[] }
  let digests : Std.HashMap Name String := ({} : Std.HashMap Name String).insert `P "d" |>.insert `Q "x"
  let record : Std.HashMap Name AutoformAuditReplayEntry := ({} : Std.HashMap Name _).insert `P e |>.insert `Q e
  let input : AutoformAuditReplayInput := { dependencies := "D", digests, record := some ("D", record) }
  let entries := #[(`P, e), (`Q, { e with digest := "x" })]
  IO.println s!"apart {(autoformAuditCovered input entries #[]).toList}"
  IO.println s!"together {(autoformAuditCovered input entries #[#[`P, `Q]]).toList}"
"""
    source = (repo_root / _PROBE_SOURCE).read_text(encoding="utf-8")
    (tmp_path / "check.lean").write_text(source + check, encoding="utf-8")
    without = {key: value for key, value in os.environ.items() if key not in {"LEAN_PATH", "AUTOFORM_AUDIT_LEAN_PATH"}}
    run = subprocess.run(["lean", "check.lean"], cwd=tmp_path, env=without, capture_output=True, text=True, timeout=300)
    assert run.returncode == 0, run.stdout + run.stderr
    # Lean prints the #eval's output as one message, after the file position.
    printed = [re.sub(r"^\S+:\d+:\d+: info: ", "", line) for line in run.stdout.splitlines()]
    assert printed == ["apart [P]", "together []"], run.stdout


# Fixture.H's definition takes a UInt32, so Lean's compiler declares `Fixture.h._boxed` for it, a name that
# is no constant of Fixture.H. Fixture.N, which nothing covers, declares a constant under that name, added with
# kernel checking off.
_AUX_FILES = {
    "Fixture/H.lean": "def Fixture.h (x : UInt32) : UInt32 := x + 1\ntheorem Fixture.h_ok : True := trivial\n",
    "Fixture/N.lean": """import Lean.Elab.Command

open Lean Elab Command

set_option debug.skip""" + """KernelTC true in
run_cmd liftCoreM <| addDecl (.thmDecl
  { name := `Fixture.h._boxed, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro })
""",
}


def test_a_constant_an_uncovered_module_declares_is_replayed_whatever_its_name(
    helper: ModuleType, tmp_path_factory: pytest.TempPathFactory
) -> None:
    if not _REAL_LEAN:
        pytest.skip("needs lake and the fixture's Lean toolchain")
    project = tmp_path_factory.mktemp("replay-aux") / "project"
    _write(project / "lean-toolchain", _TOOLCHAIN)
    _write(
        project / "lakefile.toml",
        'name = "Fixture"\ndefaultTargets = ["Fixture"]\n\n[[lean_lib]]\nname = "Fixture"\n'
        'roots = ["Fixture.H", "Fixture.N"]\n',
    )
    for path, source in _AUX_FILES.items():
        _write(project / path, source)
    built = _run(project, "lake", "build")
    assert built.returncode == 0, built.stdout + built.stderr
    archive = project / "root.tgz"
    packed = _run(project, "lake", "pack", str(archive))
    assert packed.returncode == 0, packed.stdout + packed.stderr
    full, replay = _replay_audit(helper, (project, archive), None)
    assert full.returncode != 0, full.stdout + full.stderr
    assert "while replaying declaration 'Fixture.h._boxed'" in full.stdout + full.stderr
    digest = {".".join(name): value for name, value in replay["digests"]}["Fixture.H"]
    entry = {"digest": digest, "imports": [], "uses": [], "pins": []}
    record = {"format": 1, "dependencies": replay["dependencies"], "modules": [[["Fixture", "H"], entry]]}
    # H is covered, and N's constant is still N's to replay.
    audited, _ = _replay_audit(helper, (project, archive), record)
    output = audited.stdout + audited.stderr
    assert audited.returncode != 0, output
    assert "while replaying declaration 'Fixture.h._boxed'" in output


# Fixture.t of type True, with a proof of type Nat, added with kernel checking off.
_UNCHECKED_T = """import Lean.Elab.Command

open Lean Elab Command

set_option debug.skip""" + """KernelTC true in
run_cmd liftCoreM <| addDecl (.thmDecl
  { name := `Fixture.t, levelParams := [], type := mkConst ``True, value := mkNatLit 0 })
"""


def _build_roots(project: Path, roots: list[str], files: dict[str, str], archive: str) -> tuple[Path, Path]:
    """Write *files* into *project*, build its library of *roots* and pack it as *archive*."""

    _write(project / "lean-toolchain", _TOOLCHAIN)
    _write(
        project / "lakefile.toml",
        'name = "Fixture"\ndefaultTargets = ["Fixture"]\n\n[[lean_lib]]\nname = "Fixture"\n'
        f"roots = {json.dumps(roots)}\n",
    )
    for path, source in files.items():
        _write(project / path, source)
    built = _run(project, "lake", "build")
    assert built.returncode == 0, built.stdout + built.stderr
    packed = _run(project, "lake", "pack", str(project / archive))
    assert packed.returncode == 0, packed.stdout + packed.stderr
    return project, project / archive


def test_a_record_never_covers_a_copy_main_s_replay_did_not_check(
    helper: ModuleType, tmp_path_factory: pytest.TempPathFactory
) -> None:
    if not _REAL_LEAN:
        pytest.skip("needs lake and the fixture's Lean toolchain")
    project = tmp_path_factory.mktemp("replay-unkept") / "project"
    roots = ["Fixture.A", "Fixture.C"]
    proved = "theorem Fixture.t : True := trivial\ntheorem Fixture.c : True := trivial\n"
    main = _build_roots(project, roots, {"Fixture/A.lean": _UNCHECKED_T, "Fixture/C.lean": proved}, "main.tgz")
    # Lean keeps C's copy of Fixture.t, the later one, so the full replay checks only that copy.
    full, _ = _replay_audit(helper, main, None)
    assert full.returncode == 0, full.stdout + full.stderr
    entries = {".".join(name): entry for name, entry in _printed_record(full.stdout)["modules"]}
    assert entries["Fixture.A"]["digest"] == ""
    assert entries["Fixture.C"]["digest"]
    # Once C stops stating Fixture.t, A's copy is the one the build keeps, and it is replayed.
    pull = _build_roots(project, roots, {"Fixture/C.lean": "theorem Fixture.c : True := trivial\n"}, "pull.tgz")
    audited, _ = _replay_audit(helper, pull, _printed_record(full.stdout))
    output = audited.stdout + audited.stderr
    assert audited.returncode != 0, output
    assert "while replaying declaration 'Fixture.t'" in output


def test_a_new_copy_of_a_covered_theorem_is_replayed_with_the_covered_one(
    helper: ModuleType, tmp_path_factory: pytest.TempPathFactory
) -> None:
    if not _REAL_LEAN:
        pytest.skip("needs lake and the fixture's Lean toolchain")
    project = tmp_path_factory.mktemp("replay-new-copy") / "project"
    proved = {"Fixture/C.lean": "theorem Fixture.t : True := trivial\ntheorem Fixture.c : True := trivial\n"}
    main = _build_roots(project, ["Fixture.C"], proved, "main.tgz")
    full, _ = _replay_audit(helper, main, None)
    assert full.returncode == 0, full.stdout + full.stderr
    # A pull request adds Z, whose copy of Fixture.t Lean keeps, being the later one: C is replayed with Z.
    pull = _build_roots(project, ["Fixture.C", "Fixture.Z"], {"Fixture/Z.lean": _UNCHECKED_T}, "pull.tgz")
    audited, _ = _replay_audit(helper, pull, _printed_record(full.stdout))
    output = audited.stdout + audited.stderr
    assert audited.returncode != 0, output
    assert "while replaying declaration 'Fixture.t'" in output


def test_a_record_the_probe_cannot_read_means_a_full_replay(
    helper: ModuleType, replay_project: tuple[Path, Path]
) -> None:
    full, _ = _replay_audit(helper, replay_project, None)
    record = _printed_record(full.stdout)
    record["modules"][0][1]["uses"] = "not a list"
    audited, _ = _replay_audit(helper, replay_project, record)
    assert audited.returncode == 0, audited.stdout + audited.stderr
    assert "kernel replay: all 3 root module(s) replayed, since main's record cannot be read: " in audited.stdout


# Every constant Fixture.B declares is the root package's, so both audits check it.
_ROOT_CONSTANT_FILES = {
    "hdep/lean-toolchain": _TOOLCHAIN,
    "hdep/lakefile.toml": 'name = "hdep"\ndefaultTargets = ["HDep"]\n\n[[lean_lib]]\nname = "HDep"\n',
    "hdep/HDep.lean": "def Dep.h (x : UInt32) : UInt32 := x + 1\n",
    "Fixture/A.lean": "import HDep\ntheorem Fixture.a : True := trivial\n",
    "Fixture/B.lean": """import Lean.Elab.Command

open Lean Elab Command

set_option debug.skip""" + """KernelTC true in
run_cmd liftCoreM <| addDecl (.thmDecl
  { name := `Dep.h._boxed, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro })
""",
}


def test_both_probes_audit_every_constant_a_root_module_declares(
    helper: ModuleType, tmp_path_factory: pytest.TempPathFactory
) -> None:
    if not _REAL_LEAN:
        pytest.skip("needs lake and the fixture's Lean toolchain")
    project = tmp_path_factory.mktemp("compiler-name") / "project"
    _write(project / "lean-toolchain", _TOOLCHAIN)
    _write(
        project / "lakefile.toml",
        'name = "Fixture"\ndefaultTargets = ["Fixture"]\n\n[[require]]\nname = "hdep"\npath = "hdep"\n\n'
        '[[lean_lib]]\nname = "Fixture"\nroots = ["Fixture.A", "Fixture.B"]\n',
    )
    for path, source in _ROOT_CONSTANT_FILES.items():
        _write(project / path, source)
    built = _run(project, "lake", "build")
    assert built.returncode == 0, built.stdout + built.stderr
    archive = project / "root.tgz"
    packed = _run(project, "lake", "pack", str(archive))
    assert packed.returncode == 0, packed.stdout + packed.stderr
    for audited, failure in _both_probes(helper, (project, archive), [_article("a", ["Fixture.a"])]):
        output = audited.stdout + audited.stderr
        assert audited.returncode != 0, output
        assert "while replaying declaration 'Dep.h._boxed'" in output, output
        assert failure in output, output
        assert "kernel trust clean" not in output


def test_both_probes_audit_every_module_they_load_from_the_root_package_s_build(
    helper: ModuleType, tmp_path_factory: pytest.TempPathFactory
) -> None:
    if not _REAL_LEAN:
        pytest.skip("needs lake and the fixture's Lean toolchain")
    project = tmp_path_factory.mktemp("loaded") / "project"
    files = {
        "Fixture/A.lean": "import Fixture.Extra\nimport Other\ntheorem Fixture.a : True := Fixture.extra\n",
        "Fixture/Extra.lean": "theorem Fixture.extra : True := trivial\n",
        "Other.lean": "theorem Other.other : True := trivial\n",
    }
    directory, _ = _build_roots(project, ["Fixture.A", "Fixture.Extra", "Other"], files, "root.tgz")
    contract = _contract(_article("a", ["Fixture.a"]))
    # The audit is given every module but one, as if that one were no module of the build archive: first
    # one under Fixture.A's first component, then one with a first component of its own.
    for withheld, modules in (("Fixture.Extra", ("Fixture.A", "Other")), ("Other", ("Fixture.A", "Fixture.Extra"))):
        for text in (helper.render_probe(modules), helper.render_open_probe(modules, helper.load_assumption_contract(
            _contract_file(directory / "contract.json", contract)
        ))):
            probe = directory / "probe.lean"
            probe.write_text(text, encoding="utf-8")
            audited = _run_probe(directory, probe)
            output = audited.stdout + audited.stderr
            assert audited.returncode != 0, output
            assert (
                f"{withheld} loads from the root package's build, but the audit was not given that module"
            ) in output, output
            assert "kernel trust clean" not in output


# Writes two copies of Fixture.A's .olean, rewritten with the toolchain's own Lean: TARGET.import adds an
# import of Fixture.«.».B to its header, and TARGET.rename lists its first constant as Fixture.other.
_REWRITE_MODULE = """import Lean.Environment

open Lean

def main : List String → IO Unit
  | [source, target] => do
    let (data, _) ← readModuleData ⟨source⟩
    saveModuleData ⟨target ++ ".import"⟩ `Fixture.A
      { data with imports := data.imports.push { module := Name.str (Name.str `Fixture ".") "B" } }
    saveModuleData ⟨target ++ ".rename"⟩ `Fixture.A
      { data with constNames := data.constNames.setIfInBounds 0 `Fixture.other }
  | _ => throw <| IO.userError "usage: lean --run rewrite.lean SOURCE TARGET"
"""

_A_OLEAN = Path(".lake/build/lib/lean/Fixture/A.olean")


@pytest.fixture(scope="module")
def rewritten_project(tmp_path_factory: pytest.TempPathFactory) -> tuple[Path, Path]:
    """A build of Fixture.A and Fixture.B, with each rewrite of Fixture.A's .olean beside the project."""

    if not _REAL_LEAN:
        pytest.skip("needs lake and the fixture's Lean toolchain")
    work = tmp_path_factory.mktemp("rewritten")
    files = {
        "Fixture/A.lean": "theorem Fixture.a : True := trivial\n",
        "Fixture/B.lean": "theorem Fixture.b : True := trivial\n",
    }
    project = _build_roots(work / "project", ["Fixture.A", "Fixture.B"], files, "root.tgz")
    _write(work / "lean-toolchain", _TOOLCHAIN)
    _write(work / "rewrite.lean", _REWRITE_MODULE)
    without = {key: value for key, value in os.environ.items() if key not in {"LEAN_PATH", "AUTOFORM_AUDIT_LEAN_PATH"}}
    run = subprocess.run(
        ["lean", "--run", "rewrite.lean", str(project[0] / _A_OLEAN), str(work / "A.olean")],
        cwd=work,
        env=without,
        capture_output=True,
        text=True,
        timeout=300,
    )
    assert run.returncode == 0, run.stdout + run.stderr
    return project


def _both_probes_on(
    helper: ModuleType, project: tuple[Path, Path], rewrite: str, articles: list[dict[str, object]]
) -> list[tuple[subprocess.CompletedProcess[str], str]]:
    """Run both probes with Fixture.A's .olean replaced by its *rewrite*, then put the build back."""

    olean = project[0] / _A_OLEAN
    built = olean.read_bytes()
    shutil.copyfile(project[0].parent / f"A.olean.{rewrite}", olean)
    try:
        return _both_probes(helper, project, articles)
    finally:
        olean.write_bytes(built)


def test_both_probes_refuse_a_build_that_loads_a_module_whose_name_is_not_plain(
    helper: ModuleType, rewritten_project: tuple[Path, Path]
) -> None:
    for audited, _ in _both_probes_on(helper, rewritten_project, "import", [_article("a", ["Fixture.a"])]):
        output = audited.stdout + audited.stderr
        assert audited.returncode != 0, output
        assert "which is not a plain module name" in output, output
        assert "kernel trust clean" not in output


def test_both_probes_refuse_a_root_module_whose_constant_names_do_not_match_its_constants(
    helper: ModuleType, rewritten_project: tuple[Path, Path]
) -> None:
    for audited, _ in _both_probes_on(helper, rewritten_project, "rename", [_article("a", ["Fixture.a"])]):
        output = audited.stdout + audited.stderr
        assert audited.returncode != 0, output
        assert "the constant names of root module Fixture.A do not match its constants" in output, output
        assert "kernel trust clean" not in output


@pytest.mark.skipif(not _REAL_LEAN, reason="needs lake and the fixture's Lean toolchain")
def test_a_module_name_the_audit_loads_names_one_file(repo_root: Path, tmp_path: Path) -> None:
    _write(tmp_path / "lean-toolchain", _TOOLCHAIN)
    check = """
#eval show IO Unit from do
  for name in [`Fixture.A, `Init, `Fixture.«a.b», `Fixture.«..».X, `Fixture.«.», `«a/b», `Fixture.«C:»,
      Name.mkNum `Fixture 1, Name.mkStr `Fixture "", Name.mkStr `Fixture "A\\x00", Name.mkStr `Fixture "A\\x7f",
      Name.anonymous] do
    IO.println s!"{autoformAuditPlainModuleName name}"
"""
    source = (repo_root / _PROBE_SOURCE).read_text(encoding="utf-8")
    (tmp_path / "check.lean").write_text(source + check, encoding="utf-8")
    without = {key: value for key, value in os.environ.items() if key not in {"LEAN_PATH", "AUTOFORM_AUDIT_LEAN_PATH"}}
    run = subprocess.run(["lean", "check.lean"], cwd=tmp_path, env=without, capture_output=True, text=True, timeout=300)
    assert run.returncode == 0, run.stdout + run.stderr
    printed = [re.sub(r"^\S+:\d+:\d+: info: ", "", line) for line in run.stdout.splitlines()]
    assert printed == ["true"] * 3 + ["false"] * 9, run.stdout


def test_the_audit_checks_the_proofs_of_a_module_under_lean_s_module_system(
    helper: ModuleType, tmp_path_factory: pytest.TempPathFactory
) -> None:
    # A file under Lean's module system exports its theorems without their proofs; the audit still reads
    # and checks each proof.
    if not _REAL_LEAN:
        pytest.skip("needs lake and the fixture's Lean toolchain")
    files = {
        "Fixture/M.lean": "module\n\npublic theorem Fixture.m : True := trivial\n",
        "Fixture/S.lean": "module\n\npublic theorem Fixture.s : (1 : Nat) = 2 := sorry\n",
    }
    project = _build_roots(
        tmp_path_factory.mktemp("module-system") / "project", ["Fixture.M", "Fixture.S"], files, "root.tgz"
    )
    directory, _ = project
    # Given Fixture.M alone, both probes pass.
    modules = ("Fixture.M",)
    article = _article("m", ["Fixture.m"])
    targets = _contract_file(directory / "targets.json", _contract(article, open_statements=False))
    contract = _contract_file(directory / "contract.json", _contract(article))
    for text in (
        helper.render_probe(modules, helper.load_target_contract(targets)),
        helper.render_open_probe(modules, helper.load_assumption_contract(contract)),
    ):
        probe = directory / "probe.lean"
        probe.write_text(text, encoding="utf-8")
        audited = _run_probe(directory, probe)
        assert audited.returncode == 0, audited.stdout + audited.stderr
        assert _ends_with_the_success_line(audited.stdout), audited.stdout
    audited = _strict_audit(helper, project, None)
    output = audited.stdout + audited.stderr
    assert audited.returncode != 0, output
    assert "Fixture.s depends on unexpected axiom sorryAx" in output
