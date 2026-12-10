"""The vault layout is fixed, so the tool writes it rather than describing it.

A real project came back from an agent-driven setup with chapter pages as
siblings of their directories instead of ``<chapter>/README.md``. That parses
clean and publishes a book with no chapters, so these tests pin the shape.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import stat
import subprocess
import sys
from pathlib import Path
from types import SimpleNamespace

import pytest

from autoform_cli import annotation_writer
from autoform_cli import scaffold as scaffold_module
from autoform_cli.coverage import load_coverage
from autoform_cli.graph import load_graph
from autoform_cli.scaffold import ScaffoldError, scaffold_project

_COMMENT = re.compile(r"<!--(.*?)-->", re.DOTALL)
_EXPECTED = {
    ".github/CODEOWNERS.autoform.example",
    ".github/autoform_audit.py",
    ".github/workflows/autoform-verify.yml",
    ".github/workflows/blueprint-pages.yml",
    ".gitignore",
    "README.md",
    "blueprint/.gitignore",
    "blueprint/README.md",
    "blueprint/coverage/README.md",
    "blueprint/roadmap/README.md",
    "blueprint/sources/README.md",
    "mkdocs.yml",
    "theme/main.html",
}


def test_template_list_names_every_tracked_template() -> None:
    # Scaffolding reads only the listed paths, so an unlisted template would never ship.
    tracked = subprocess.run(
        ["git", "ls-files", "-z"],
        cwd=Path(__file__).parents[1] / "autoform_cli" / "templates",
        capture_output=True,
        check=True,
    ).stdout.decode("utf-8")
    assert set(tracked.split("\0")) - {""} == scaffold_module._TEMPLATE_PATHS


@pytest.mark.parametrize(
    ("relative", "content"),
    [
        ("github/__pycache__/autoform_audit.cpython-test.pyc", b"\x00binary cache"),
        # Finder metadata is binary, so decoding it as a template stopped init.
        (".DS_Store", b"\x00\x00\x00\x01Bud1\x00\x00\x10\x00\xff\xfe"),
        # An editor backup is valid UTF-8, so it was copied into the project.
        ("README.md~", b"# Stale backup\n"),
    ],
)
def test_scaffold_ignores_stray_files_in_the_templates_folder(
    relative: str, content: bytes, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    templates = tmp_path / "templates"
    shutil.copytree(scaffold_module._TEMPLATES, templates)
    (templates / relative).parent.mkdir(exist_ok=True)
    (templates / relative).write_bytes(content)
    monkeypatch.setattr(scaffold_module, "_TEMPLATES", templates)

    project = tmp_path / "project"
    result = scaffold_project(
        project,
        title="Stray-safe",
        autoform_source="https://example.test/autoform.git",
        autoform_ref="1" * 40,
    )

    assert set(result.written) == _EXPECTED


def test_template_snapshot_rejects_links(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    templates = tmp_path / "templates"
    shutil.copytree(scaffold_module._TEMPLATES, templates)
    outside = tmp_path / "outside"
    outside.write_text("not a template\n", encoding="utf-8")
    (templates / "README.md").unlink()
    try:
        (templates / "README.md").symlink_to(outside)
    except OSError:
        pytest.skip("the test filesystem cannot create symbolic links")
    monkeypatch.setattr(scaffold_module, "_TEMPLATES", templates)

    with pytest.raises(ScaffoldError, match="template file is not a regular non-link file"):
        scaffold_project(tmp_path / "project", title="Link-free")

    assert not (tmp_path / "project").exists()


def test_scaffold_rejects_an_incomplete_installed_template_snapshot(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    templates = tmp_path / "templates"
    shutil.copytree(scaffold_module._TEMPLATES, templates)
    (templates / "theme" / "main.html").unlink()
    monkeypatch.setattr(scaffold_module, "_TEMPLATES", templates)

    with pytest.raises(ScaffoldError, match="template tree is incomplete"):
        scaffold_project(
            tmp_path / "project",
            title="Complete only",
            autoform_source="https://example.test/autoform.git",
            autoform_ref="1" * 40,
        )

    assert not (tmp_path / "project").exists()


@pytest.mark.skipif(not hasattr(os, "mkfifo"), reason="FIFOs are unavailable")
def test_template_snapshot_rejects_non_regular_files_without_blocking(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    templates = tmp_path / "templates"
    shutil.copytree(scaffold_module._TEMPLATES, templates)
    (templates / "README.md").unlink()
    os.mkfifo(templates / "README.md")
    monkeypatch.setattr(scaffold_module, "_TEMPLATES", templates)

    with pytest.raises(ScaffoldError, match="template file is not a regular non-link file"):
        scaffold_project(tmp_path / "project", title="Regular files only")


def test_template_snapshot_bounds_file_size(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    templates = tmp_path / "templates"
    shutil.copytree(scaffold_module._TEMPLATES, templates)
    (templates / "README.md").write_bytes(b"12345")
    monkeypatch.setattr(scaffold_module, "_MAX_TEMPLATE_FILE_BYTES", 4)

    with pytest.raises(ScaffoldError, match="4-byte limit"):
        scaffold_module._read_templates(templates)


def test_scaffold_uses_the_template_snapshot_validated_for_its_pin(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    templates = tmp_path / "templates"
    shutil.copytree(scaffold_module._TEMPLATES, templates)
    original_readme = (templates / "README.md").read_bytes()
    monkeypatch.setattr(scaffold_module, "_TEMPLATES", templates)

    def pin(retained: tuple[tuple[str, bytes, int], ...]) -> tuple[str, str]:
        assert dict((relative, content) for relative, content, _mode in retained)[
            "README.md"
        ] == original_readme
        (templates / "README.md").write_text("replacement\n", encoding="utf-8")
        return "", ""

    monkeypatch.setattr(scaffold_module, "plugin_pin", pin)
    project = tmp_path / "project"

    scaffold_project(project, title="Stable snapshot")

    assert (project / "README.md").read_bytes() != b"replacement\n"
    assert b"Stable snapshot" in (project / "README.md").read_bytes()


def test_scaffold_writes_the_whole_vault(tmp_path: Path) -> None:
    result = scaffold_project(
        tmp_path,
        title="Finite Flat",
        repository_url="https://example.test/repo",
        autoform_source="https://example.test/autoform.git",
        autoform_ref="1" * 40,
    )

    assert set(result.written) == _EXPECTED
    assert result.skipped == ()
    for relative in _EXPECTED:
        assert (tmp_path / relative).is_file(), relative


def test_scaffold_rejects_non_utf8_template_text(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    templates = tmp_path / "templates"
    shutil.copytree(scaffold_module._TEMPLATES, templates)
    (templates / "README.md").write_bytes(b"\xff")
    monkeypatch.setattr(scaffold_module, "_TEMPLATES", templates)

    with pytest.raises(ScaffoldError, match="template tree contains invalid text"):
        scaffold_project(tmp_path / "project", title="Invalid")


def test_init_does_not_create_a_lean_project_shell(tmp_path: Path) -> None:
    scaffold_project(tmp_path, title="Finite Flat")

    assert not (tmp_path / "lakefile.toml").exists()
    assert not (tmp_path / "lean-toolchain").exists()
    assert not (tmp_path / "src/FiniteFlat.lean").exists()


def test_init_never_moves_a_vault_to_annotations(tmp_path: Path) -> None:
    """Only `project new` writes the annotation writer's template: a vault
    whose facts are in frontmatter keeps them there for `migrate links`."""

    page = tmp_path / "blueprint/roadmap/result.md"
    page.parent.mkdir(parents=True)
    page.write_text("---\ndeclaration: lemma\n---\n\n# Result\n", encoding="utf-8")
    scaffold_project(tmp_path, title="Finite Flat")
    scaffold_project(tmp_path, title="Finite Flat", force=True)

    assert not (tmp_path / "blueprint/links").exists()
    assert load_graph(tmp_path / "blueprint", frontmatter_facts=True).nodes["result"].declaration == "lemma"


def test_scaffolded_vault_validates_immediately(tmp_path: Path) -> None:
    """A fresh project must pass `autoform check` before any mathematics."""

    scaffold_project(tmp_path, title="Finite Flat")
    graph = load_graph(tmp_path / "blueprint")

    assert set(graph.nodes) == {"roadmap"}
    assert graph.nodes["roadmap"].parent is None


def test_scaffolded_vault_has_a_valid_incomplete_coverage_contract(tmp_path: Path) -> None:
    scaffold_project(tmp_path, title="Finite Flat")

    coverage, issues = load_coverage(tmp_path / "blueprint")

    assert issues == ()
    assert coverage is not None
    assert coverage.counts == {
        "MAPPED": 1,
        "DECOMPOSED": 0,
        "INVENTORIED": 0,
        "DEFERRED": 0,
        "OUT": 0,
    }
    assert not coverage.complete


def test_user_values_are_not_reinterpreted_as_template_tokens(tmp_path: Path) -> None:
    title = "Literal {{AUTOFORM_SOURCE_YAML}} token"

    scaffold_project(
        tmp_path,
        title=title,
        autoform_source="https://example.test/autoform.git",
        autoform_ref="0" * 40,
    )

    mkdocs = (tmp_path / "mkdocs.yml").read_text(encoding="utf-8")
    readme = (tmp_path / "README.md").read_text(encoding="utf-8")
    assert f'site_name: "{title}"' in mkdocs
    assert title in readme
    assert '""https://example.test/autoform.git""' not in mkdocs


def test_substitutions_reach_the_site_config(tmp_path: Path) -> None:
    scaffold_project(
        tmp_path,
        title="Finite Flat",
        repository_url="https://example.test/repo",
        autoform_source="https://example.test/autoform.git",
        autoform_ref="0" * 40,
    )

    mkdocs = (tmp_path / "mkdocs.yml").read_text(encoding="utf-8")
    # Quoted: a title is a YAML scalar, not bare text pasted after a colon.
    assert 'site_name: "Finite Flat"' in mkdocs
    assert 'repo_url: "https://example.test/repo"' in mkdocs
    assert "- navigation.prune" in mkdocs

    verify = (tmp_path / ".github/workflows/autoform-verify.yml").read_text(encoding="utf-8")
    assert 'AUTOFORM_SOURCE: "https://example.test/autoform.git"' in verify
    assert f'AUTOFORM_REF: "{"0" * 40}"' in verify
    assert '"git+${AUTOFORM_SOURCE}@${AUTOFORM_REF}"' in verify
    assert "python3 .github/autoform_audit.py" in verify


def test_no_placeholder_survives_anywhere(tmp_path: Path) -> None:
    """`${{ }}` is Actions syntax and `{{declName}}` is Lean interpolation.

    Only our own UPPER_SNAKE placeholders must be gone.
    """
    import re

    placeholder = re.compile(r"\{\{[A-Z_]+\}\}")
    scaffold_project(tmp_path, title="Finite Flat")

    for path in sorted(tmp_path.rglob("*")):
        if path.is_file():
            assert not placeholder.search(path.read_text(encoding="utf-8")), path


def test_rerun_is_idempotent_and_reports_what_it_left(tmp_path: Path) -> None:
    options = {
        "autoform_source": "https://example.test/autoform.git",
        "autoform_ref": "1" * 40,
    }
    scaffold_project(tmp_path, title="Finite Flat", **options)
    (tmp_path / "blueprint/README.md").write_text("# Hand written\n", encoding="utf-8")

    again = scaffold_project(tmp_path, title="Finite Flat", **options)

    assert again.written == ()
    assert set(again.skipped) == _EXPECTED
    assert (tmp_path / "blueprint/README.md").read_text(encoding="utf-8") == "# Hand written\n"


def test_force_overwrites(tmp_path: Path) -> None:
    scaffold_project(tmp_path, title="Finite Flat")
    (tmp_path / "mkdocs.yml").write_text("stale\n", encoding="utf-8")

    scaffold_project(tmp_path, title="Finite Flat", force=True)

    assert 'site_name: "Finite Flat"' in (tmp_path / "mkdocs.yml").read_text(encoding="utf-8")


@pytest.mark.parametrize(
    ("relative", "expected"),
    [
        ("mkdocs.yml", b'site_name: "Finite Flat"'),
        ("theme/main.html", b'{% extends "base.html" %}'),
    ],
)
def test_force_atomically_breaks_hard_links_for_rendered_and_static_files(
    relative: str, expected: bytes, tmp_path: Path
) -> None:
    project = tmp_path / "project"
    destination = project / relative
    destination.parent.mkdir(parents=True)
    linked = tmp_path / "authored-original"
    linked.write_bytes(b"authored\n")
    os.link(linked, destination)
    original_inode = linked.stat().st_ino

    scaffold_project(project, title="Finite Flat", force=True)

    assert expected in destination.read_bytes()
    assert destination.stat().st_ino != original_inode
    assert linked.stat().st_ino == original_inode
    assert linked.read_bytes() == b"authored\n"


@pytest.mark.skipif(os.name != "posix", reason="exact POSIX template modes are unavailable")
def test_scaffold_normalizes_template_modes_independently_of_installer_umask(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    templates = tmp_path / "templates"
    shutil.copytree(scaffold_module._TEMPLATES, templates)
    for template in templates.rglob("*"):
        if template.is_file():
            template.chmod(0o775 if template.stat().st_mode & stat.S_IXUSR else 0o664)
    monkeypatch.setattr(scaffold_module, "_TEMPLATES", templates)
    project = tmp_path / "project"

    result = scaffold_project(
        project,
        title="Canonical modes",
        autoform_source="https://example.test/autoform.git",
        autoform_ref="1" * 40,
    )

    modes = {relative: stat.S_IMODE((project / relative).stat().st_mode) for relative in result.written}
    assert modes.pop(".github/autoform_audit.py") == 0o755
    assert set(modes.values()) == {0o644}


def test_refuses_an_empty_title(tmp_path: Path) -> None:
    with pytest.raises(ScaffoldError, match="title must not be empty"):
        scaffold_project(tmp_path, title="   ")


def test_refuses_a_symlinked_target(tmp_path: Path) -> None:
    real = tmp_path / "real"
    real.mkdir()
    link = tmp_path / "link"
    link.symlink_to(real, target_is_directory=True)

    with pytest.raises(ScaffoldError, match="symlink"):
        scaffold_project(link, title="Finite Flat")


def test_cli_reports_json(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    from autoform_cli.__main__ import main

    assert (
        main(
            [
                "init",
                str(tmp_path),
                "--title",
                "Finite Flat",
                "--autoform-source",
                "https://example.test/autoform.git",
                "--autoform-ref",
                "1" * 40,
                "--json",
            ]
        )
        == 0
    )
    payload = json.loads(capsys.readouterr().out)

    assert payload["project"] == "Finite Flat"
    assert set(payload["written"]) == _EXPECTED


def test_authoring_guidance_never_reaches_the_published_site(tmp_path: Path) -> None:
    """Guidance is for the author in the vault, not for a reader on the site.

    The first live run published the scaffold's own instructions as the body of
    the roadmap page. Guidance now lives in HTML comments, so the agent still
    reads it while the rendered page stays clean: no sentence of a comment in
    any vault page may reach a published page.
    """

    from autoform_cli.ui.render import render_site

    scaffold_project(tmp_path / "project", title="Finite Flat")
    vault = tmp_path / "project/blueprint"
    guidance = {
        sentence
        for page in vault.rglob("*.md")
        for comment in _COMMENT.findall(page.read_text(encoding="utf-8"))
        for sentence in re.split(r"(?<=[.!?])\s+", " ".join(comment.split()))
        if len(sentence.split()) >= 4
    }
    site = tmp_path / "site-src"
    render_site(vault, site)

    assert len(guidance) > 20
    for page in sorted(site.rglob("*.md")):
        visible = " ".join(_COMMENT.sub("", page.read_text(encoding="utf-8")).split())
        assert not [sentence for sentence in guidance if sentence in visible], f"{page.name} publishes guidance"


def test_an_empty_vault_reads_as_empty_not_as_a_tutorial(tmp_path: Path) -> None:
    """Each page of a new vault shows its title and at most one line, list or table; its guidance is in comments."""

    scaffold_project(tmp_path, title="Finite Flat")

    for page in sorted((tmp_path / "blueprint").rglob("*.md")):
        visible = _COMMENT.sub("", page.read_text(encoding="utf-8"))
        title, *blocks = [block for block in re.split(r"\n\s*\n", visible.strip()) if block.strip()]
        assert title.startswith("# "), page
        # More is a tutorial, and an empty section publishes as an empty heading.
        assert len(blocks) <= 1 and not any(block.startswith("#") for block in blocks), (page, blocks)


def test_scaffold_merges_autoform_rules_into_lake_gitignore(tmp_path: Path) -> None:
    lake_ignore = b"/.lake\n# project-specific\n"
    (tmp_path / ".gitignore").write_bytes(lake_ignore)

    result = scaffold_project(tmp_path, title="Finite Flat")

    merged = (tmp_path / ".gitignore").read_bytes()
    assert merged.startswith(lake_ignore)
    for rule in (b".lake/", b"site/", b"site-src/", b".autoform-publication-*/", b"*.log"):
        assert merged.splitlines().count(rule) == 1
    assert ".gitignore" in result.written
    assert ".gitignore" not in result.skipped

    again = scaffold_project(tmp_path, title="Finite Flat")
    assert (tmp_path / ".gitignore").read_bytes() == merged
    assert ".gitignore" in again.skipped


@pytest.mark.parametrize(
    "lake_ignore",
    [b"/.lake\r\n# local\r\n", b"/.lake\n# no final newline"],
)
def test_gitignore_merge_preserves_existing_line_endings_and_content(
    lake_ignore: bytes, tmp_path: Path
) -> None:
    destination = tmp_path / ".gitignore"
    destination.write_bytes(lake_ignore)

    scaffold_project(tmp_path, title="Finite Flat")

    merged = destination.read_bytes()
    assert merged.startswith(lake_ignore)
    assert b"site/\n" in merged


@pytest.mark.skipif(not hasattr(os, "mkfifo"), reason="FIFOs are unavailable")
def test_gitignore_merge_rejects_a_fifo_without_blocking(tmp_path: Path) -> None:
    os.mkfifo(tmp_path / ".gitignore")

    with pytest.raises(ScaffoldError, match="non-regular .gitignore"):
        scaffold_project(tmp_path, title="Finite Flat")


def test_gitignore_merge_rejects_oversized_input(tmp_path: Path) -> None:
    (tmp_path / ".gitignore").write_bytes(
        b"x" * (scaffold_module._MAX_GITIGNORE_BYTES + 1)
    )

    with pytest.raises(ScaffoldError, match="larger than"):
        scaffold_project(tmp_path, title="Finite Flat")


def test_gitignore_append_never_overwrites_a_concurrent_replacement(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    destination = tmp_path / ".gitignore"
    destination.write_text("/.lake\n", encoding="utf-8")
    replacement = tmp_path / "replacement"
    replacement.write_text("changed concurrently\n", encoding="utf-8")
    original_write = os.write
    replaced = False

    def replace_before_append(descriptor: int, content: bytes) -> int:
        nonlocal replaced
        if not replaced:
            os.replace(replacement, destination)
            replaced = True
        return original_write(descriptor, content)

    monkeypatch.setattr(scaffold_module.os, "write", replace_before_append)

    with pytest.raises(ScaffoldError, match="may have been partially appended"):
        scaffold_module._append_gitignore_rules(destination, b"/.lake\nsite/\n")
    assert destination.read_text(encoding="utf-8") == "changed concurrently\n"


def test_gitignore_append_reports_an_in_place_concurrent_edit(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    destination = tmp_path / ".gitignore"
    destination.write_bytes(b"/.lake\n")
    original_write = os.write
    edited = False

    def edit_before_append(descriptor: int, content: bytes) -> int:
        nonlocal edited
        if not edited:
            with destination.open("ab") as authored:
                authored.write(b"author-concurrent\n")
                authored.flush()
                os.fsync(authored.fileno())
            edited = True
        return original_write(descriptor, content)

    monkeypatch.setattr(scaffold_module.os, "write", edit_before_append)

    with pytest.raises(ScaffoldError, match="may have been partially appended"):
        scaffold_module._append_gitignore_rules(destination, b"/.lake\nsite/\n")
    content = destination.read_bytes()
    assert content.startswith(b"/.lake\nauthor-concurrent\n")
    assert b"site/\n" in content


def test_gitignore_append_reports_a_partial_write(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    destination = tmp_path / ".gitignore"
    original = b"/.lake\n"
    destination.write_bytes(original)
    original_write = os.write
    calls = 0

    def fail_after_one_byte(descriptor: int, content: bytes) -> int:
        nonlocal calls
        calls += 1
        if calls == 1:
            return original_write(descriptor, content[:1])
        raise OSError("injected append failure")

    monkeypatch.setattr(scaffold_module.os, "write", fail_after_one_byte)

    with pytest.raises(ScaffoldError, match="may have been partially appended"):
        scaffold_module._append_gitignore_rules(destination, b"/.lake\nsite/\n")
    assert destination.read_bytes().startswith(original)
    assert len(destination.read_bytes()) == len(original) + 1


def test_gitignore_merge_refuses_hard_links(tmp_path: Path) -> None:
    project = tmp_path / "project"
    project.mkdir()
    authored = tmp_path / "authored-ignore"
    authored.write_text("/.lake\n", encoding="utf-8")
    destination = project / ".gitignore"
    os.link(authored, destination)
    original_inode = authored.stat().st_ino

    with pytest.raises(ScaffoldError, match="hard-linked .gitignore"):
        scaffold_module._append_gitignore_rules(destination, b"/.lake\nsite/\n")

    assert authored.read_text(encoding="utf-8") == "/.lake\n"
    assert authored.stat().st_ino == original_inode
    assert destination.stat().st_ino == original_inode
    assert destination.read_text(encoding="utf-8") == "/.lake\n"


def test_windows_cross_interface_gitignore_identity_ignores_ctime_only(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    destination = tmp_path / ".gitignore"
    destination.write_bytes(b"/.lake\n")
    original_fstat = os.fstat
    original_stat = os.stat

    def view(metadata: os.stat_result, changed_ns: int) -> SimpleNamespace:
        return SimpleNamespace(
            st_dev=metadata.st_dev,
            st_ino=metadata.st_ino,
            st_mode=metadata.st_mode,
            st_size=metadata.st_size,
            st_mtime_ns=metadata.st_mtime_ns,
            st_ctime_ns=changed_ns,
            st_nlink=metadata.st_nlink,
            st_file_attributes=0,
        )

    monkeypatch.setattr(scaffold_module.os, "fstat", lambda descriptor: view(original_fstat(descriptor), 10))
    monkeypatch.setattr(
        scaffold_module.os,
        "stat",
        lambda path, **kwargs: view(original_stat(path, **kwargs), 20),
    )
    monkeypatch.setattr(scaffold_module, "_WINDOWS_STAT_VIEWS", True)

    assert not scaffold_module._append_gitignore_rules(destination, b"/.lake\n")
    assert destination.read_bytes() == b"/.lake\n"


def test_scaffolded_blueprint_tracks_authored_structure(tmp_path: Path) -> None:
    scaffold_project(tmp_path, title="Finite Flat")

    ignored = (tmp_path / "blueprint/.gitignore").read_text(encoding="utf-8").splitlines()

    assert "dependencies.md" in ignored
    assert "structure.md" not in ignored
    # A read-back write killed by SIGTERM or SIGKILL leaves its staging file.
    assert ".autoform-readback-*.tmp" in ignored


def test_scaffolded_theme_defers_navigation_to_the_book(tmp_path: Path) -> None:
    """Autoform derives reading order from the vault, so MkDocs must not.

    This used to be prose in the Setup skill telling an agent to strip the
    global previous/next controls. It is now a property of the file we write.
    """

    scaffold_project(tmp_path, title="Finite Flat")
    theme = (tmp_path / "theme/main.html").read_text(encoding="utf-8")
    mkdocs = (tmp_path / "mkdocs.yml").read_text(encoding="utf-8")

    # Material renders previous/next in its footer partial; overriding the
    # whole footer suppresses it, because Autoform derives reading order from
    # the vault and shows it in the sidebar.
    assert '{% block footer %}' in theme
    assert "md-footer" in theme
    assert "md-footer__link" not in theme
    assert "docs_dir: site-src" in mkdocs
    assert "md_in_html" in mkdocs
    assert "custom_dir: theme" in mkdocs
    assert "name: material" in mkdocs


def test_the_scaffolded_site_follows_the_readers_light_or_dark_setting(tmp_path: Path) -> None:
    """One `scheme: slate` made every published blueprint dark for every reader.

    Material picks the entry whose media query matches, shows the entry's
    toggle to switch to the next, and draws the first before its script runs,
    so light comes first. The explorer's own switch clicks these entries.
    """
    import yaml

    scaffold_project(tmp_path, title="Finite Flat")
    mkdocs = (tmp_path / "mkdocs.yml").read_text(encoding="utf-8")
    # The whole file carries a python/name tag that safe_load refuses; the theme block is plain YAML.
    theme = mkdocs[mkdocs.index("\ntheme:\n") : mkdocs.index("\nplugins:")]

    palette = yaml.safe_load(theme)["theme"]["palette"]

    assert [(entry["media"], entry["scheme"]) for entry in palette] == [
        ("(prefers-color-scheme: light)", "default"),
        ("(prefers-color-scheme: dark)", "slate"),
    ]
    assert all(entry["toggle"]["name"] for entry in palette)


def test_the_generated_verify_workflow_only_reads_the_repository(tmp_path: Path) -> None:
    yaml = pytest.importorskip("yaml")
    scaffold_project(tmp_path, title="Finite Flat", autoform_ref="1" * 40)

    verify = yaml.safe_load((tmp_path / ".github/workflows/autoform-verify.yml").read_text(encoding="utf-8"))

    assert verify["permissions"] == {"contents": "read"}
    # The compile job also reads Actions, to find main's build, and the audit job, main's replay record.
    assert {name: job["permissions"] for name, job in verify["jobs"].items() if "permissions" in job} == {
        "compile": {"contents": "read", "actions": "read"},
        "audit": {"contents": "read", "actions": "read"},
    }


def test_generated_ci_pins_the_checkout_that_scaffolded_it(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """A floating ref installs an Autoform that may not have this CLI.

    `facebookresearch/autoform-bot@main` predates `autoform_cli` entirely, so
    defaulting to it meant every scaffolded project's first CI run installed a
    build with no `autoform` command. The pin now comes from the checkout doing
    the scaffolding, which is immutable and known-good by construction.
    """

    checkout = tmp_path / "checkout"
    (checkout / "autoform_cli").mkdir(parents=True)
    shutil.copy2(Path(scaffold_module.__file__), checkout / "autoform_cli" / "scaffold.py")
    shutil.copytree(scaffold_module._TEMPLATES, checkout / "autoform_cli" / "templates")
    head = _repository(checkout, "https://example.test/autoform.git")
    monkeypatch.setattr(scaffold_module, "_here", lambda: checkout)
    monkeypatch.setattr(scaffold_module, "_TEMPLATES", checkout / "autoform_cli" / "templates")
    project = tmp_path / "project"

    scaffold_project(project, title="Finite Flat")
    source, ref = scaffold_module.plugin_pin()
    verify = (project / ".github/workflows/autoform-verify.yml").read_text(encoding="utf-8")

    assert f"AUTOFORM_SOURCE: {json.dumps(source)}" in verify
    assert f"AUTOFORM_REF: {json.dumps(ref)}" in verify
    assert '"git+${AUTOFORM_SOURCE}@${AUTOFORM_REF}"' in verify
    assert re.fullmatch(r"[0-9a-f]{40}", ref), "the pin must be an immutable commit"
    assert ref == head
    assert "@main" not in verify


def test_init_writes_the_review_check_but_never_the_marker(tmp_path: Path) -> None:
    """The gate is opt-in: init writes the step that honours the marker, never
    the marker itself, neither for a new project nor on repair."""

    scaffold_project(tmp_path, title="Finite Flat", autoform_ref="1" * 40)
    verify = (tmp_path / ".github/workflows/autoform-verify.yml").read_text(encoding="utf-8")

    # The check derives its own evidence, so CI extracts once.
    assert "autoform review check blueprint --lean-root .\n" in verify
    assert not (tmp_path / "blueprint/.autoform-review").exists()
    # A rerun repairs what is missing, and the marker is not missing.
    scaffold_project(tmp_path, title="Finite Flat", autoform_ref="1" * 40)
    assert not (tmp_path / "blueprint/.autoform-review").exists()


def _gnu_sha256sum(tmp_path: Path) -> bool:
    """Whether ``sha256sum --check --strict`` works here, as on GitHub's runners."""

    probe = tmp_path / "sha256-probe"
    probe.write_bytes(b"")
    line = f"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  {probe}\n"
    try:
        checked = subprocess.run(["sha256sum", "--check", "--strict"], input=line, text=True, capture_output=True)
    except OSError:
        return False
    return checked.returncode == 0


@pytest.mark.parametrize(
    ("setup", "status", "enabled", "message"),
    [
        ("nothing", 0, False, ""),
        ("cards", 1, False, "review cards or approvals exist without blueprint/.autoform-review"),
        ("approval", 1, False, "review cards or approvals exist without blueprint/.autoform-review"),
        ("annotated approval", 1, False, "review cards or approvals exist without blueprint/.autoform-review"),
        ("marker", 0, True, ""),
        ("marker with cards", 0, True, ""),
        ("wrong marker", 1, False, "invalid Autoform review policy marker"),
        ("linked marker", 1, False, "invalid Autoform review policy marker"),
    ],
)
def test_the_review_gate_runs_with_the_marker_and_fails_on_reviews_without_it(
    tmp_path: Path, setup: str, status: int, enabled: bool, message: str
) -> None:
    """The workflow's Detect step, run as CI runs it: the check is on only with
    a valid marker, and cards or approvals without one fail instead of going
    unchecked."""

    yaml = pytest.importorskip("yaml")
    if shutil.which("bash") is None or shutil.which("git") is None:
        pytest.skip("needs bash and git")
    if "marker" in setup and setup != "linked marker" and not _gnu_sha256sum(tmp_path):
        pytest.skip("needs GNU sha256sum, as on GitHub's runners")
    project = tmp_path / "project"
    scaffold_project(project, title="Finite Flat", autoform_ref="1" * 40)
    steps = yaml.safe_load((project / ".github/workflows/autoform-verify.yml").read_text(encoding="utf-8"))["jobs"]
    (script,) = [step["run"] for job in steps.values() for step in job.get("steps", []) if step.get("name") == "Detect statement review"]
    marker = project / "blueprint/.autoform-review"
    if setup in {"cards", "marker with cards"}:
        (project / "blueprint/readbacks/af_0123456789abcdef01234567").mkdir(parents=True)
    if setup == "approval":
        (project / "blueprint/roadmap/result.md").write_text(
            "---\nreview_approved: sha256:" + "a" * 64 + "\n---\n\n# Result\n", encoding="utf-8"
        )
    if setup == "annotated approval":  # as `migrate links` writes it
        blueprint = project / "blueprint"
        facts = {"review_approved": "sha256:" + "a" * 64}
        changes = annotation_writer.encode(blueprint, blueprint / "roadmap/result.md", facts)
        annotation_writer.write({path: data for path, data in changes.items() if data is not None}, {})
    if setup in {"marker", "marker with cards"}:
        marker.write_text("autoform-review-policy/v1\n", encoding="utf-8")
    elif setup == "wrong marker":
        marker.write_text("autoform-review-policy/v2\n", encoding="utf-8")
    elif setup == "linked marker":
        (tmp_path / "elsewhere").write_text("autoform-review-policy/v1\n", encoding="utf-8")
        marker.symlink_to(tmp_path / "elsewhere")
    subprocess.run(["git", "init", "-q"], cwd=project, check=True)
    subprocess.run(["git", "add", "-A"], cwd=project, check=True)
    environment = tmp_path / "github-env"
    environment.write_text("", encoding="utf-8")

    ran = subprocess.run(
        ["bash", "-c", script],
        cwd=project,
        env={**os.environ, "GITHUB_ENV": str(environment)},
        capture_output=True,
        text=True,
    )

    assert ran.returncode == status, ran.stderr
    assert ("AUTOFORM_REVIEW_ENABLED=true" in environment.read_text(encoding="utf-8")) == enabled
    assert message in ran.stderr


def test_both_workflows_pin_the_autoform_source_and_ref_init_was_given(tmp_path: Path) -> None:
    """Each workflow carries its own copy of the pin: a Pages workflow that lost
    its ref would publish a site from another Autoform than verify checked."""

    yaml = pytest.importorskip("yaml")
    source, ref = "https://example.test/autoform.git", "1" * 40
    scaffold_project(tmp_path, title="Pinned", autoform_source=source, autoform_ref=ref)

    for name in ("autoform-verify.yml", "blueprint-pages.yml"):
        env = yaml.safe_load((tmp_path / ".github/workflows" / name).read_text(encoding="utf-8"))["env"]
        assert (env["AUTOFORM_SOURCE"], env["AUTOFORM_REF"]) == (source, ref), name


# Stands in for uvx: runs the installed CLI, and only from the pinned source and revision.
_PINNED_UVX = """#!/bin/sh
if [ "$1" != "--from" ] || [ "$2" != "git+$EXPECTED_SOURCE@$EXPECTED_REF" ] || [ "$3" != "autoform" ]; then
  echo "uvx stand-in: not the pinned Autoform: $*" >&2
  exit 97
fi
shift 3
exec "$AUTOFORM_PYTHON" -m autoform_cli "$@"
"""


@pytest.mark.skipif(shutil.which("bash") is None, reason="bash is not installed")
@pytest.mark.parametrize("cycle", [False, True], ids=["acyclic", "cycle"])
def test_the_verify_workflow_checks_the_dag_with_the_pinned_autoform(tmp_path: Path, cycle: bool) -> None:
    """The workflow's validation step, run as CI runs it with the workflow's own
    env: a valid blueprint passes, and a dependency cycle fails the step."""

    yaml = pytest.importorskip("yaml")
    source, ref = "https://example.test/autoform.git", "1" * 40
    project = tmp_path / "project"
    scaffold_project(project, title="Checked", autoform_source=source, autoform_ref=ref)
    if cycle:
        roadmap = project / "blueprint/roadmap"
        (roadmap / "a.md").write_text("# A\n\nFirst.\n\n## Depends on\n\n- [B](b.md)\n", encoding="utf-8")
        (roadmap / "b.md").write_text("# B\n\nSecond.\n\n## Depends on\n\n- [A](a.md)\n", encoding="utf-8")
    workflow = yaml.safe_load((project / ".github/workflows/autoform-verify.yml").read_text(encoding="utf-8"))
    (run,) = [step["run"] for step in workflow["jobs"]["compile"]["steps"] if step.get("name") == "Validate the theorem DAG"]
    script, stubs = tmp_path / "step.sh", tmp_path / "bin"
    script.write_text(run, encoding="utf-8")
    stubs.mkdir()
    (stubs / "uvx").write_text(_PINNED_UVX, encoding="utf-8")
    (stubs / "uvx").chmod(0o755)

    # The step sets no `shell:`, so GitHub runs it with `bash -e {0}`.
    ran = subprocess.run(
        ["bash", "-e", str(script)],
        cwd=project,
        env={
            **os.environ,
            **workflow["env"],
            "PATH": f"{stubs}{os.pathsep}{os.environ['PATH']}",
            "EXPECTED_SOURCE": source,
            "EXPECTED_REF": ref,
            "AUTOFORM_PYTHON": sys.executable,
        },
        capture_output=True,
        text=True,
        timeout=120,
    )

    output = ran.stdout + ran.stderr
    if cycle:
        assert ran.returncode == 1 and "dependency cycle: a -> b -> a" in output, output
    else:
        assert ran.returncode == 0 and "OK: 1 articles, 0 dependencies" in output, output


# What a statement-review step mentions: a review or skeleton command, a
# --review flag, the skeleton report's directory or artifact, or Lean set up
# for the review.
_REVIEW_MARKERS = ("autoform review", "autoform skeleton", "--review", "autoform-skeleton", "for statement review")


def test_statement_review_steps_run_only_in_projects_that_opted_in(tmp_path: Path) -> None:
    """A project without the review marker never extracts a skeleton report,
    and its Lean-mapped articles need no durable article_id, so a review step
    that ran there would fail its CI. Steps are found by what they mention, not
    by name, so a step added later is held to the gate too."""

    yaml = pytest.importorskip("yaml")
    scaffold_project(tmp_path, title="Finite Flat", autoform_ref="1" * 40)
    jobs = yaml.safe_load((tmp_path / ".github/workflows/autoform-verify.yml").read_text(encoding="utf-8"))["jobs"]
    review = [
        step
        for job in jobs.values()
        for step in job.get("steps", [])
        if any(marker in json.dumps(step) for marker in _REVIEW_MARKERS)
    ]

    assert "Verify statement reviews" in [step.get("name") for step in review]
    for step in review:
        assert step.get("if") == "env.AUTOFORM_REVIEW_ENABLED == 'true'", f"{step.get('name')} runs without the opt-in"


@pytest.mark.parametrize(
    "checkout_pin", [("https://example.test/ours.git", "1" * 40), ("", "")], ids=["checkout-pinned", "no-checkout-pin"]
)
def test_an_explicit_source_and_ref_are_written_as_given(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, checkout_pin: tuple[str, str]
) -> None:
    """They win over the checkout's own pin, and over the default source when there is none."""
    monkeypatch.setattr(scaffold_module, "plugin_pin", lambda _templates=None: checkout_pin)
    scaffold_project(tmp_path, title="Probe", autoform_source="https://example.test/other.git", autoform_ref="3" * 40)

    verify = (tmp_path / ".github/workflows/autoform-verify.yml").read_text(encoding="utf-8")
    assert 'AUTOFORM_SOURCE: "https://example.test/other.git"' in verify
    assert f'AUTOFORM_REF: "{"3" * 40}"' in verify


def test_no_ci_rather_than_a_guessed_pin(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """A wrong pin is worse than no pin, because it fails silently.

    Installed as a plugin, Autoform is a directory copy with no `.git`, so
    `plugin_pin` has nothing to read. It used to fall back to
    `facebookresearch/autoform-bot@main`, a commit predating the CLI, and every
    project scaffolded that way got CI that died at the first step.
    """
    monkeypatch.setattr(scaffold_module, "plugin_pin", lambda _templates=None: ("", ""))
    result = scaffold_module.scaffold_project(tmp_path, title="Finite Flat")

    assert result.unpinned is True
    assert not (tmp_path / ".github/workflows/autoform-verify.yml").exists()
    assert not (tmp_path / ".github/workflows/blueprint-pages.yml").exists()
    assert not (tmp_path / ".github/autoform_audit.py").exists()
    assert (tmp_path / ".github/CODEOWNERS.autoform.example").is_file()
    assert ".github/autoform_audit.py" in result.skipped
    assert ".github/workflows/autoform-verify.yml" in result.skipped
    # Everything a project needs to be authored still lands.
    assert (tmp_path / "blueprint/roadmap/README.md").is_file()
    assert (tmp_path / "mkdocs.yml").is_file()


def test_unpinned_rerun_reports_the_inert_example_as_existing(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    from autoform_cli.__main__ import main

    monkeypatch.setattr(scaffold_module, "plugin_pin", lambda _templates=None: ("", ""))
    args = ["init", str(tmp_path), "--title", "Finite Flat"]
    assert main(args) == 0
    capsys.readouterr()

    assert main(args) == 0
    output = capsys.readouterr().out

    assert "= .github/CODEOWNERS.autoform.example (exists, left alone)" in output
    assert "= .github/autoform_audit.py (no Autoform ref to pin)" in output


def test_a_ref_alone_restores_ci(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """The commit is the unguessable half; the repository has a sane default.

    Setup tells the agent to pass `--autoform-ref`. If the source had to be
    supplied too, following that instruction would still yield no CI, and the
    fail-closed behaviour would be indistinguishable from a broken flag.
    """
    monkeypatch.setattr(scaffold_module, "plugin_pin", lambda _templates=None: ("", ""))
    result = scaffold_module.scaffold_project(tmp_path, title="Finite Flat", autoform_ref="2" * 40)

    assert result.unpinned is False
    verify = (tmp_path / ".github/workflows/autoform-verify.yml").read_text(encoding="utf-8")
    assert f"AUTOFORM_SOURCE: {json.dumps(scaffold_module.DEFAULT_AUTOFORM_SOURCE)}" in verify
    assert f'AUTOFORM_REF: "{"2" * 40}"' in verify


def test_codeowners_example_names_no_owner_until_a_maintainer_does(tmp_path: Path) -> None:
    """The tool cannot know who maintains a project, so its example is inert."""
    scaffold_project(
        tmp_path,
        title="Finite Flat",
        autoform_source="https://example.test/autoform.git",
        autoform_ref="1" * 40,
    )
    example = tmp_path / ".github/CODEOWNERS.autoform.example"
    lines = example.read_text(encoding="utf-8").splitlines()

    assert all(not line.strip() or line.startswith("#") for line in lines)
    assert lines[-2:] == ["# /blueprint/roadmap/README.md @OWNER", "# /.github/ @OWNER"]
    assert not (tmp_path / ".github/CODEOWNERS").exists()


@pytest.mark.parametrize("existing", [".github/CODEOWNERS", "CODEOWNERS", "docs/CODEOWNERS"])
def test_codeowners_example_never_touches_active_rules(existing: str, tmp_path: Path) -> None:
    (tmp_path / existing).parent.mkdir(parents=True, exist_ok=True)
    (tmp_path / existing).write_text("* @existing-owner\n", encoding="utf-8")

    result = scaffold_project(
        tmp_path,
        title="Finite Flat",
        autoform_source="https://example.test/autoform.git",
        autoform_ref="1" * 40,
        force=True,
    )

    assert ".github/CODEOWNERS.autoform.example" in result.written
    assert (tmp_path / existing).read_text(encoding="utf-8") == "* @existing-owner\n"


@pytest.mark.parametrize("ref", ["main", "0f018613", "v1.0.0", "2" * 39, ("2" * 39) + "Z"])
def test_a_mutable_ref_is_refused(ref: str, tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """Hand-supplying a branch is the bug this gate exists to prevent.

    Setup asks the agent to find the commit the plugin came from. An agent that
    answers `main` would pin CI to whatever that branch points at next week,
    which is how projects got a build with no `autoform` command in the first
    place. The scaffold refuses instead of writing CI that rots.
    """
    monkeypatch.setattr(scaffold_module, "plugin_pin", lambda _templates=None: ("", ""))
    with pytest.raises(scaffold_module.ScaffoldError) as caught:
        scaffold_module.scaffold_project(tmp_path, title="Finite Flat", autoform_ref=ref)

    assert "40-character commit sha" in str(caught.value)
    assert not (tmp_path / ".github").exists()
    assert not (tmp_path / "blueprint").exists()


@pytest.mark.parametrize(
    "source",
    [
        "https://user@example.test/autoform.git",
        "https://user:secret@example.test/autoform.git",
        "https://example.test:443/autoform.git",
        "https://example.test/autoform.git?",
        "https://example.test/autoform.git?token=secret",
        "https://example.test/autoform.git#",
        "https://example.test/autoform.git#fragment",
        "https://example.test/auto form.git",
        "https://example.test/autoform.git\nrun: pwned",
        "https://example.test/autoform.git\tother",
        "https://example.test/autoform.git\x00tail",
        "https://example.test/autoform.git\x7ftail",
        "https://example.test/%61utoform.git",
        "https://example.test/owner/../autoform.git",
        "https://example.test/${{secrets.TOKEN}}/autoform.git",
        "https://example.test/autoform",
        "https://example.test/autoform.git$(touch pwned)",
        "http://example.test/autoform.git",
        "file:///tmp/autoform.git",
        "git@example.test:owner/autoform.git",
    ],
)
def test_an_unsafe_explicit_source_is_refused_without_persisting_it(
    source: str, tmp_path: Path
) -> None:
    with pytest.raises(ScaffoldError) as caught:
        scaffold_project(
            tmp_path,
            title="Finite Flat",
            autoform_source=source,
            autoform_ref="2" * 40,
        )

    assert "safe credential-free HTTPS Git URL" in str(caught.value)
    assert source not in str(caught.value)
    assert not tmp_path.exists() or list(tmp_path.iterdir()) == []


def test_an_unsafe_plugin_pin_fails_closed_without_persisting_credentials(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    secret_source = "https://token:secret@example.test/autoform.git"
    monkeypatch.setattr(
        scaffold_module,
        "plugin_pin",
        lambda _templates=None: (secret_source, "2" * 40),
    )

    result = scaffold_module.scaffold_project(tmp_path, title="Finite Flat")

    assert result.unpinned is True
    assert (tmp_path / ".github/CODEOWNERS.autoform.example").is_file()
    assert not (tmp_path / ".github/autoform_audit.py").exists()
    assert secret_source not in "\n".join(
        path.read_text(encoding="utf-8")
        for path in tmp_path.rglob("*")
        if path.is_file()
    )


def test_plugin_pin_is_empty_outside_a_checkout(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(scaffold_module, "_git", lambda *args, **kwargs: None)
    monkeypatch.setattr(scaffold_module, "_marketplace_checkout", lambda: None)
    assert scaffold_module.plugin_pin() == ("", "")


class _Distribution:
    """An installed ``autoform`` as ``importlib.metadata`` reports it: by
    default, the install of the code these tests run."""

    version = "0.6.0"

    def __init__(self, direct_url: dict[str, object] | str | None, root: Path | None = None) -> None:
        self._direct_url = direct_url
        self._root = root or Path(scaffold_module.__file__).resolve().parent.parent

    def read_text(self, name: str) -> str | None:
        if name != "direct_url.json" or self._direct_url is None:
            return None
        return self._direct_url if isinstance(self._direct_url, str) else json.dumps(self._direct_url)

    def locate_file(self, path: str) -> Path:
        return self._root / path


@pytest.fixture
def revision(monkeypatch: pytest.MonkeyPatch):
    """Call ``autoform_revision`` afresh, as each process does once."""

    def call(
        direct_url: dict[str, object] | str | None, checkout: Path | None = None, *, root: Path | None = None
    ) -> tuple[str, str, str]:
        monkeypatch.setattr(
            scaffold_module.importlib.metadata, "distribution", lambda _name: _Distribution(direct_url, root)
        )
        monkeypatch.setattr(scaffold_module, "_checkout_root", lambda _directory: checkout)
        scaffold_module.autoform_revision.cache_clear()
        return scaffold_module.autoform_revision()

    yield call
    scaffold_module.autoform_revision.cache_clear()


def test_the_autoform_revision_is_the_commit_an_install_from_git_records(revision) -> None:
    """Generated CI runs Autoform with uvx from Git, which records the commit and repository it built."""
    commit = "1cf2ca825fec5e6d3303e24374e218bf3e8ab5c1"
    direct_url = {
        "url": "https://github.com/facebookresearch/autoform-bot.git",
        "vcs_info": {"vcs": "git", "commit_id": commit, "requested_revision": "main"},
    }

    assert revision(direct_url) == ("0.6.0", commit, "https://github.com/facebookresearch/autoform-bot.git")


def test_the_autoform_revision_publishes_only_a_credential_free_github_repository(revision) -> None:
    """The site publishes the source, so a mirror's host stays private; uv records no ``.git``."""
    commit = "1cf2ca825fec5e6d3303e24374e218bf3e8ab5c1"

    def source(url: str) -> str:
        return revision({"url": url, "vcs_info": {"vcs": "git", "commit_id": commit}})[2]

    assert source("https://token@github.com/o/r.git") == ""
    assert source("https://git.corp.example/o/r.git") == ""
    assert source("https://10.0.0.7/o/r.git") == ""
    assert source("https://github.com/o/r") == "https://github.com/o/r.git"


def test_the_autoform_revision_takes_only_a_git_commit_the_running_code_was_installed_from(
    revision, tmp_path: Path
) -> None:
    """Code run from another tree, through PYTHONPATH, does not take the install's commit."""
    commit = "1CF2CA825FEC5E6D3303E24374E218BF3E8AB5C1"
    direct_url = {"url": "https://github.com/o/r.git", "vcs_info": {"vcs": "git", "commit_id": commit}}

    assert revision(direct_url) == ("0.6.0", commit.lower(), "https://github.com/o/r.git")
    assert revision(direct_url, root=tmp_path / "site-packages") == ("0.6.0", "", "")
    assert revision({**direct_url, "vcs_info": {"vcs": "hg", "commit_id": commit}}) == ("0.6.0", "", "")


def test_the_autoform_revision_reads_an_unreadable_record_as_no_record(revision, monkeypatch) -> None:
    assert revision("{") == ("0.6.0", "", "")
    assert revision("[" * 100_000) == ("0.6.0", "", "")

    def missing(_name: str) -> None:
        raise scaffold_module.importlib.metadata.PackageNotFoundError("autoform")

    monkeypatch.setattr(scaffold_module.importlib.metadata, "distribution", missing)
    scaffold_module.autoform_revision.cache_clear()
    assert scaffold_module.autoform_revision() == ("", "", "")


def test_the_autoform_revision_of_a_checkout_counts_only_while_it_is_unmodified(revision, tmp_path: Path) -> None:
    """An editable install records a directory, not a commit, so the checkout answers, as plugin_pin's does."""
    checkout = tmp_path / "autoform"
    head = _autoform_checkout(checkout, "https://github.com/facebookresearch/autoform-bot.git")
    editable = {"url": checkout.as_uri(), "dir_info": {"editable": True}}

    assert revision(editable, checkout) == ("0.6.0", head, "https://github.com/facebookresearch/autoform-bot.git")
    (checkout / "autoform_cli" / "scaffold.py").write_text("# edited\n", encoding="utf-8")
    assert revision(editable, checkout) == ("0.6.0", "", "")
    assert revision(None, None) == ("0.6.0", "", "")


def _repository(path: Path, remote: str, *, advertise: bool = True) -> str:
    """Make *path* a real one-commit checkout and return its HEAD sha."""
    path.mkdir(parents=True, exist_ok=True)
    run = ["git", "-c", "user.email=t@test", "-c", "user.name=Test"]
    subprocess.run([*run, "init", "-q"], cwd=path, check=True)
    subprocess.run([*run, "remote", "add", "origin", remote], cwd=path, check=True)
    subprocess.run([*run, "add", "--all"], cwd=path, check=True)
    subprocess.run([*run, "commit", "-q", "--allow-empty", "-m", "first"], cwd=path, check=True)
    done = subprocess.run(
        [*run, "rev-parse", "HEAD"], cwd=path, capture_output=True, text=True, check=True
    )
    head = done.stdout.strip()
    if advertise:
        subprocess.run(
            [*run, "update-ref", "refs/remotes/origin/main", head], cwd=path, check=True
        )
    return head


def _git_output(path: Path, *args: str) -> str:
    run = ["git", "-c", "user.email=t@test", "-c", "user.name=Test", *args]
    return subprocess.run(run, cwd=path, capture_output=True, text=True, check=True).stdout.strip()


def _autoform_checkout(path: Path, remote: str, *, advertise: bool = True) -> str:
    """Commit a copy of this scaffold and its templates at *path*; return HEAD."""
    (path / "autoform_cli").mkdir(parents=True)
    shutil.copy2(Path(scaffold_module.__file__), path / "autoform_cli" / "scaffold.py")
    shutil.copytree(scaffold_module._TEMPLATES, path / "autoform_cli" / "templates")
    return _repository(path, remote, advertise=advertise)


def _run_from(monkeypatch: pytest.MonkeyPatch, root: Path) -> None:
    monkeypatch.setattr(scaffold_module, "_here", lambda: root)
    monkeypatch.setattr(scaffold_module, "_TEMPLATES", root / "autoform_cli" / "templates")


def _fake_plugin_install(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> tuple[Path, Path, str]:
    """Lay out a plugin cache copy and the real checkout it was copied from."""
    checkout = tmp_path / "src" / "autoform-bot"
    head = _autoform_checkout(checkout, "git@github.com:owner/autoform-bot.git")
    copied = tmp_path / ".claude/plugins/cache/autoform/autoform/0.5.0"
    shutil.copytree(checkout / "autoform_cli", copied / "autoform_cli")
    _run_from(monkeypatch, copied)

    registry = tmp_path / "known_marketplaces.json"
    registry.write_text(
        json.dumps({"autoform": {"installLocation": str(checkout)}}), encoding="utf-8"
    )
    monkeypatch.setattr(scaffold_module, "_PLUGIN_REGISTRY", registry)
    return checkout, copied, head


def test_an_installed_plugin_pins_from_the_marketplace_checkout(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """The copy has no `.git`, but the checkout it was copied from does.

    Without this, `init` under a plugin can only fail closed, and the operator
    is asked for a commit that nothing on their machine reports. That is a real
    provenance record, not the guess `plugin_pin` refuses to make.
    """
    _, _, head = _fake_plugin_install(tmp_path, monkeypatch)

    assert scaffold_module.plugin_pin() == (
        "https://github.com/owner/autoform-bot.git",
        head,
    )


def test_plugin_pin_is_empty_when_git_digests_are_unavailable(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    def unavailable(*_args: object, **_kwargs: object) -> None:
        raise ValueError("unsupported hash type")

    _fake_plugin_install(tmp_path, monkeypatch)
    digests = SimpleNamespace(new=unavailable, sha1=unavailable, sha256=unavailable)
    monkeypatch.setattr(scaffold_module, "hashlib", digests)

    assert scaffold_module.plugin_pin() == ("", "")


def test_plugin_pin_omits_a_local_commit_no_remote_tracking_ref_contains(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    _autoform_checkout(tmp_path / "checkout", "https://example.test/fork.git", advertise=False)
    _run_from(monkeypatch, tmp_path / "checkout")

    assert scaffold_module.plugin_pin() == ("", "")


def test_plugin_pin_ignores_git_replacement_objects(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    checkout = tmp_path / "checkout"
    original = _autoform_checkout(checkout, "https://example.test/autoform.git")
    renderer = checkout / "autoform_cli" / "scaffold.py"
    renderer.write_bytes(renderer.read_bytes() + b"\n# replacement behavior\n")
    _git_output(checkout, "commit", "-q", "-m", "replacement", "autoform_cli/scaffold.py")
    replacement = _git_output(checkout, "rev-parse", "HEAD")
    replacement_bytes = renderer.read_bytes()
    _git_output(checkout, "checkout", "-q", "--detach", original)
    renderer.write_bytes(replacement_bytes)
    _git_output(checkout, "add", "autoform_cli/scaffold.py")
    _git_output(checkout, "replace", original, replacement)
    for cached in ((), ("--cached",)):
        diff = subprocess.run(["git", "diff", *cached, "--quiet", "HEAD", "--"], cwd=checkout)
        assert diff.returncode == 0
    _run_from(monkeypatch, checkout)

    assert scaffold_module.plugin_pin() == ("", "")


def test_plugin_pin_prefers_canonical_upstream_over_a_containing_fork_origin(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    checkout = tmp_path / "checkout"
    _autoform_checkout(checkout, "https://example.test/fork.git")
    _git_output(checkout, "commit", "-q", "--allow-empty", "-m", "upstream head")
    head = _git_output(checkout, "rev-parse", "HEAD")
    _git_output(checkout, "update-ref", "refs/remotes/origin/main", head)
    canonical = "https://github.com/facebookresearch/autoform-bot.git"
    _git_output(checkout, "remote", "add", "upstream", canonical)
    _git_output(checkout, "update-ref", "refs/remotes/upstream/main", head)
    _run_from(monkeypatch, checkout)

    assert scaffold_module.plugin_pin() == (scaffold_module.DEFAULT_AUTOFORM_SOURCE, head)


def test_plugin_pin_skips_a_remote_whose_url_is_not_utf8(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    checkout = tmp_path / "checkout"
    head = _autoform_checkout(checkout, "https://example.test/fork.git")
    _git_output(checkout, "remote", "add", "upstream", scaffold_module.DEFAULT_AUTOFORM_SOURCE)
    _git_output(checkout, "update-ref", "refs/remotes/upstream/main", head)
    config = checkout / ".git" / "config"
    config.write_bytes(config.read_bytes().replace(b"example.test/fork", b"example.test/\xff"))
    _run_from(monkeypatch, checkout)

    assert scaffold_module.plugin_pin() == (scaffold_module.DEFAULT_AUTOFORM_SOURCE, head)


def _tag_clone(tmp_path: Path, *options: str) -> tuple[Path, str]:
    """Clone tag v0.6.0 at depth 1, as marketplace installs do; return clone and tag sha."""
    source = tmp_path / "source"
    tagged = _autoform_checkout(source, "https://example.test/unused.git", advertise=False)
    _git_output(source, "tag", "v0.6.0")
    _git_output(source, "commit", "-q", "--allow-empty", "-m", "after the tag")
    _git_output(tmp_path, "clone", "-q", "--bare", str(source), "bare.git")
    clone = tmp_path / "clone"
    _git_output(
        tmp_path,
        "-c",
        "advice.detachedHead=false",
        "clone",
        "-q",
        "--depth",
        "1",
        "--branch",
        "v0.6.0",
        *options,
        (tmp_path / "bare.git").as_uri(),
        str(clone),
    )
    _git_output(clone, "remote", "set-url", "origin", "https://example.test/fork.git")
    return clone, tagged


@pytest.mark.parametrize("options", [(), ("--single-branch",)], ids=["claude", "muse"])
def test_plugin_pin_accepts_a_depth_one_tag_clone(
    options: tuple[str, ...], tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Claude Code and Muse Code clone a marketplace ref with no refs/remotes/."""
    clone, tagged = _tag_clone(tmp_path, *options)
    assert _git_output(clone, "for-each-ref", "--format=%(refname)") == "refs/tags/v0.6.0"
    _run_from(monkeypatch, clone)

    assert scaffold_module.plugin_pin() == ("https://example.test/fork.git", tagged)


def test_plugin_pin_omits_a_local_commit_on_top_of_a_tag_clone(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    clone, _ = _tag_clone(tmp_path)
    _git_output(clone, "commit", "-q", "--allow-empty", "-m", "local")
    _run_from(monkeypatch, clone)

    assert scaffold_module.plugin_pin() == ("", "")


@pytest.mark.parametrize("claims_tag", [False, True])
def test_a_fetched_tag_is_credited_only_to_the_remote_that_fetched_it(
    claims_tag: bool, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """A preferred canonical remote must not borrow the fork's tag; a shared one counts for neither."""
    clone, tagged = _tag_clone(tmp_path)
    _git_output(clone, "remote", "add", "upstream", scaffold_module.DEFAULT_AUTOFORM_SOURCE)
    if claims_tag:
        _git_output(
            clone, "config", "--add", "remote.upstream.fetch", "+refs/tags/v0.6.0:refs/tags/v0.6.0"
        )
    _run_from(monkeypatch, clone)

    expected = ("", "") if claims_tag else ("https://example.test/fork.git", tagged)
    assert scaffold_module.plugin_pin() == expected


def test_a_remote_with_an_unread_name_keeps_a_fetched_tag_from_counting(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """A remote whose name pinning does not read might fetch the same tag, so the tag counts for nobody."""
    clone, _ = _tag_clone(tmp_path)
    _git_output(clone, "config", "remote._x.url", "https://example.test/other.git")
    _git_output(clone, "config", "--add", "remote._x.fetch", "+refs/tags/v0.6.0:refs/tags/v0.6.0")
    _run_from(monkeypatch, clone)

    assert scaffold_module.plugin_pin() == ("", "")


@pytest.mark.parametrize(
    "changed",
    [
        "checkout-scaffold",
        "checkout-template",
        "copy-scaffold",
        "copy-template",
        "copy-executable-mode",
    ],
)
def test_plugin_pin_fails_closed_when_checkout_or_copy_bytes_do_not_match_head(
    changed: str, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    checkout, copied, _ = _fake_plugin_install(tmp_path, monkeypatch)
    selected = checkout if changed.startswith("checkout-") else copied
    if changed == "copy-executable-mode":
        if os.name != "posix":
            pytest.skip("exact POSIX template modes are unavailable")
        (selected / "autoform_cli" / "templates" / "README.md").chmod(0o755)
    if changed.endswith("scaffold"):
        path = selected / "autoform_cli" / "scaffold.py"
        path.write_bytes(path.read_bytes() + b"\n# changed\n")
    elif changed in {"checkout-template", "copy-template"}:
        path = selected / "autoform_cli" / "templates" / "README.md"
        path.write_bytes(path.read_bytes() + b"\nchanged\n")

    assert scaffold_module.plugin_pin() == ("", "")


@pytest.mark.parametrize(
    "change", ["tracked", "listed-template-not-committed", "template-executable-mode"]
)
def test_direct_checkout_pin_requires_a_matching_tracked_surface(
    change: str, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    checkout = tmp_path / "checkout"
    head = _autoform_checkout(checkout, "https://example.test/autoform.git")
    _run_from(monkeypatch, checkout)
    assert scaffold_module.plugin_pin() == ("https://example.test/autoform.git", head)

    if change == "tracked":
        path = checkout / "autoform_cli" / "scaffold.py"
        path.write_bytes(path.read_bytes() + b"\n# dirty\n")
    elif change == "listed-template-not-committed":
        # Still on disk, so the scaffold reads it, but the pinned commit lacks it.
        _git_output(checkout, "rm", "-q", "--cached", "autoform_cli/templates/theme/main.html")
        _git_output(checkout, "commit", "-q", "-m", "untrack a listed template")
        # Keep the remote containing HEAD so only the tree comparison can refuse.
        _git_output(checkout, "update-ref", "refs/remotes/origin/main", "HEAD")
        assert scaffold_module._git_checkout_clean(checkout)
    else:
        if os.name != "posix":
            pytest.skip("exact POSIX template modes are unavailable")
        (checkout / "autoform_cli" / "templates" / "README.md").chmod(0o755)

    assert scaffold_module.plugin_pin() == ("", "")


def test_checkout_pin_ignores_git_variables_that_name_another_repository(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    checkout = tmp_path / "checkout"
    head = _autoform_checkout(checkout, "https://example.test/autoform.git")
    hooked = tmp_path / "hooked"
    hooked.mkdir()
    _git_output(hooked, "init", "-q")
    # A file the checkout lacks, so Git asked about the hook's repository sees changes.
    (hooked / "hooked.txt").write_text("the hook's repository\n")
    _git_output(hooked, "add", "hooked.txt")
    _git_output(hooked, "commit", "-q", "-m", "the hook's repository")
    plain = tmp_path / "plain"
    plain.mkdir()
    _run_from(monkeypatch, checkout)
    # A Git hook runs with GIT_DIR and GIT_INDEX_FILE naming its own repository.
    # Before, Git took any directory for that repository's work tree.
    monkeypatch.setenv("GIT_DIR", str(hooked / ".git"))
    monkeypatch.setenv("GIT_INDEX_FILE", str(hooked / ".git" / "index"))

    assert scaffold_module._checkout_root(plain) is None
    assert scaffold_module._git_checkout_clean(checkout)
    assert scaffold_module.plugin_pin() == ("https://example.test/autoform.git", head)


def test_direct_checkout_pin_ignores_unrelated_untracked_files(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    checkout = tmp_path / "checkout"
    head = _autoform_checkout(checkout, "https://example.test/autoform.git")
    (checkout / "large-unrelated-output").write_bytes(b"x" * (1024 * 1024))
    # The scaffold never reads a template the list does not name.
    (checkout / "autoform_cli" / "templates" / "untracked-extra").write_bytes(b"\x00\x00\x00\x01Bud1")
    _run_from(monkeypatch, checkout)

    assert scaffold_module.plugin_pin() == ("https://example.test/autoform.git", head)


def test_plugin_pin_ignores_files_the_template_list_does_not_name(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    _, copied, head = _fake_plugin_install(tmp_path, monkeypatch)
    (copied / "autoform_cli" / "templates" / "extra").write_text("not a listed template\n", encoding="utf-8")

    assert scaffold_module.plugin_pin() == ("https://github.com/owner/autoform-bot.git", head)


@pytest.mark.skipif(os.name != "posix", reason="exact POSIX template modes are unavailable")
def test_plugin_pin_accepts_umask_permission_noise(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    checkout, copied, head = _fake_plugin_install(tmp_path, monkeypatch)
    for root in (checkout, copied):
        (root / "autoform_cli" / "scaffold.py").chmod(0o664)
        for template in (root / "autoform_cli" / "templates").rglob("*"):
            if template.is_file():
                template.chmod(0o775 if template.stat().st_mode & stat.S_IXUSR else 0o664)

    assert scaffold_module._git_checkout_clean(checkout)
    assert scaffold_module.plugin_pin() == (
        "https://github.com/owner/autoform-bot.git",
        head,
    )


def test_an_unrelated_marketplace_checkout_is_not_trusted(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """A location that is not Autoform would pin CI to somebody else's repo."""
    checkout, _, _ = _fake_plugin_install(tmp_path, monkeypatch)
    (checkout / "autoform_cli" / "scaffold.py").unlink()

    assert scaffold_module._marketplace_checkout() is None
    assert scaffold_module.plugin_pin() == ("", "")


def test_a_copy_inside_an_unrelated_repository_is_not_its_provenance(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """`git -C` searches upwards, and the answer it finds is confidently wrong.

    Installed into a project's own virtualenv, Autoform sits under that
    project's checkout. Asking for "its" origin and HEAD then describes the
    project, so its CI would be pinned to install the project instead of
    Autoform, at a sha that moves with every commit the author makes.
    """
    project = tmp_path / "their-project"
    _repository(project, "https://github.com/someone/their-project.git")
    installed = project / ".venv/lib/python3.12/site-packages"
    installed.mkdir(parents=True)
    monkeypatch.setattr(scaffold_module, "_here", lambda: installed)
    monkeypatch.setattr(scaffold_module, "_PLUGIN_REGISTRY", tmp_path / "absent.json")

    assert scaffold_module._checkout_root(installed) is None
    assert scaffold_module.plugin_pin() == ("", "")


def test_a_branch_in_the_marketplace_checkout_is_refused(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Whatever the provenance says, only a full sha may reach the workflows."""
    checkout, _, _ = _fake_plugin_install(tmp_path, monkeypatch)

    def fake_git(*args: str, root: Path | None = None) -> str | None:
        if args[:2] == ("rev-parse", "--show-toplevel"):
            return str(checkout)
        return "https://example.test/a.git" if args[0] == "remote" else "main"

    monkeypatch.setattr(scaffold_module, "_git", fake_git)

    assert scaffold_module.plugin_pin() == ("", "")


def test_a_symlinked_subdirectory_cannot_redirect_the_scaffold(tmp_path: Path) -> None:
    """Rejecting a symlinked root is not enough; any component can redirect.

    `project/blueprint` pointing elsewhere sent the whole vault outside the
    project, and --force would have overwritten whatever it found there.
    """
    project = tmp_path / "project"
    outside = tmp_path / "outside"
    project.mkdir()
    outside.mkdir()
    (project / "blueprint").symlink_to(outside)

    with pytest.raises(scaffold_module.ScaffoldError) as caught:
        scaffold_module.scaffold_project(project, title="Probe")

    assert "outside the project" in str(caught.value)
    assert list(outside.iterdir()) == []


def test_a_dangling_destination_symlink_cannot_redirect_the_scaffold(tmp_path: Path) -> None:
    """`Path.exists()` is false for a link whose outside target is absent."""
    project = tmp_path / "project"
    outside = tmp_path / "outside" / "mkdocs.yml"
    project.mkdir()
    (project / "mkdocs.yml").symlink_to(outside)

    with pytest.raises(scaffold_module.ScaffoldError, match="outside the project"):
        scaffold_module.scaffold_project(project, title="Probe")

    assert not outside.exists()


@pytest.mark.parametrize(
    ("created", "variant"),
    [
        ("Blueprint/Basic.lean", "Blueprint"),
        ("MkDocs.yml", "MkDocs.yml"),
        # KELVIN SIGN: casefold() maps it to k.
        ("m\u212adocs.yml", "m\u212adocs.yml"),
        # LONG S: casefold() maps it to s, lower() does not, and APFS treats it as s.
        ("mkdoc\u017f.yml", "mkdoc\u017f.yml"),
        (".GitHub/dependabot.yml", ".GitHub"),
        (".github/Workflows/ci.yml", ".github/Workflows"),
        (".github/workflows/Autoform-Verify.yml", ".github/workflows/Autoform-Verify.yml"),
        (".github/workflows/Blueprint-Pages.yml", ".github/workflows/Blueprint-Pages.yml"),
        ("Readme.md", "Readme.md"),
        (".GitIgnore", ".GitIgnore"),
        ("Theme/main.html", "Theme"),
    ],
)
@pytest.mark.parametrize("force", [False, True])
def test_scaffold_refuses_case_variants_of_managed_paths(
    created: str, variant: str, force: bool, tmp_path: Path
) -> None:
    """Git and Linux CI see only the exact spelling of a managed path.

    A case-insensitive filesystem wrote the vault into a `Blueprint/` Lean
    library or took `MkDocs.yml` for `mkdocs.yml`, and a case-sensitive one
    wrote a second copy beside the variant. Either way the run succeeded.
    """
    project = tmp_path / "project"
    (project / created).parent.mkdir(parents=True, exist_ok=True)
    (project / created).write_bytes(b"authored\n")
    before = {path: path.read_bytes() if path.is_file() else None for path in project.rglob("*")}

    with pytest.raises(ScaffoldError, match=re.escape(f"{variant} differs only in letter case")):
        scaffold_project(
            project,
            title="Probe",
            autoform_source="https://example.test/autoform.git",
            autoform_ref="1" * 40,
            force=force,
        )

    assert {path: path.read_bytes() if path.is_file() else None for path in project.rglob("*")} == before


def test_case_collision_check_never_lists_through_a_link(tmp_path: Path) -> None:
    """A linked exact spelling is refused as a link, not listed for case variants."""
    project = tmp_path / "project"
    outside = tmp_path / "outside"
    (outside / "Roadmap").mkdir(parents=True)
    project.mkdir()
    (project / "blueprint").symlink_to(outside)

    with pytest.raises(ScaffoldError, match="outside the project") as caught:
        scaffold_project(project, title="Probe")

    assert "letter case" not in str(caught.value)
    assert list(outside.iterdir()) == [outside / "Roadmap"]


@pytest.mark.parametrize("force", [False, True])
def test_scaffold_refuses_a_case_variant_beside_the_exact_spelling(force: bool, tmp_path: Path) -> None:
    """On a case-sensitive filesystem, init used to write `blueprint/` beside a `Blueprint/` Lean library.

    A rerun there meets both spellings, and the variant is still refused.
    """
    project = tmp_path / "project"
    (project / "blueprint").mkdir(parents=True)
    (project / "blueprint/README.md").write_bytes(b"authored\n")
    if (project / "Blueprint").exists():
        pytest.skip("the filesystem folds letter case")
    (project / "Blueprint").mkdir()
    (project / "Blueprint/Basic.lean").write_bytes(b"authored\n")
    before = {path: path.read_bytes() if path.is_file() else None for path in project.rglob("*")}

    with pytest.raises(ScaffoldError, match=r"^Blueprint differs only in letter case"):
        scaffold_project(
            project,
            title="Probe",
            autoform_source="https://example.test/autoform.git",
            autoform_ref="1" * 40,
            force=force,
        )

    assert {path: path.read_bytes() if path.is_file() else None for path in project.rglob("*")} == before


def test_case_collision_refusal_names_every_variant_once(tmp_path: Path) -> None:
    """Every variant is named once, though all six vault paths run through `Blueprint/`."""
    project = tmp_path / "project"
    for created in ("Blueprint/Basic.lean", "MkDocs.yml"):
        (project / created).parent.mkdir(parents=True, exist_ok=True)
        (project / created).write_bytes(b"authored\n")
    before = {path: path.read_bytes() if path.is_file() else None for path in project.rglob("*")}

    with pytest.raises(ScaffoldError) as caught:
        scaffold_project(
            project,
            title="Probe",
            autoform_source="https://example.test/autoform.git",
            autoform_ref="1" * 40,
            force=True,
        )

    assert [issue.split(" differs ")[0] for issue in caught.value.issues] == ["Blueprint", "MkDocs.yml"]
    assert {path: path.read_bytes() if path.is_file() else None for path in project.rglob("*")} == before


def test_case_collision_check_refuses_a_directory_it_cannot_list(tmp_path: Path) -> None:
    """A directory that cannot be listed could hold a variant, so the check fails closed."""
    project = tmp_path / "project"
    (project / ".github").mkdir(parents=True)
    before = {path: path.read_bytes() if path.is_file() else None for path in project.rglob("*")}
    original_scandir = os.scandir

    def deny_github(path: str | os.PathLike[str]):
        if os.path.realpath(path) == os.path.realpath(project / ".github"):
            raise PermissionError(13, "Permission denied", os.fspath(path))
        return original_scandir(path)

    with pytest.MonkeyPatch.context() as patch:
        patch.setattr(scaffold_module.os, "scandir", deny_github)
        with pytest.raises(ScaffoldError, match="cannot list a directory to check for letter-case collisions"):
            scaffold_project(
                project,
                title="Probe",
                autoform_source="https://example.test/autoform.git",
                autoform_ref="1" * 40,
                force=True,
            )

    # Compared only after the patch is undone, because Path.rglob lists through os.scandir too.
    assert {path: path.read_bytes() if path.is_file() else None for path in project.rglob("*")} == before


def test_a_source_without_a_ref_does_not_borrow_this_checkouts_commit(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """A sha identifies a commit in one repository, not in any repository.

    Keeping the inferred ref while replacing the source emitted
    `git+other.git@our-sha`, which does not resolve in `other`.
    """
    monkeypatch.setattr(
        scaffold_module,
        "plugin_pin",
        lambda _templates=None: ("https://example.test/ours.git", "1" * 40),
    )
    result = scaffold_module.scaffold_project(
        tmp_path, title="Probe", autoform_source="https://example.test/other.git"
    )

    assert result.unpinned is True
    assert not (tmp_path / ".github/workflows/autoform-verify.yml").exists()


@pytest.mark.parametrize(
    ("title", "repository_url"),
    [
        # `site_name: Algebra: Foundations` would be a nested mapping, not a title.
        ("Algebra: Foundations", ""),
        ('The "Hard" Case', ""),
        ("safe\n---\nsite_name: pwned\t\x00", "https://example.test/repo\nextra: value"),
    ],
    ids=["colon", "quotes", "control-characters"],
)
def test_user_text_stays_one_yaml_scalar_with_its_value(tmp_path: Path, title: str, repository_url: str) -> None:
    import yaml

    scaffold_project(tmp_path, title=title, repository_url=repository_url)

    config = (tmp_path / "mkdocs.yml").read_text(encoding="utf-8")
    assert "\x00" not in config and not any(line.strip() == "---" for line in config.splitlines())
    (site_name,) = [line for line in config.splitlines() if line.startswith("site_name:")]
    assert yaml.safe_load(site_name) == {"site_name": title}
    if repository_url:
        (repo_url,) = [line for line in config.splitlines() if line.startswith("repo_url:")]
        assert yaml.safe_load(repo_url) == {"repo_url": repository_url}


def test_an_uppercase_ref_is_accepted(tmp_path: Path) -> None:
    """Git prints shas lowercase but resolves them either way; a sha copied
    from a web UI is valid input rather than a mistake."""
    result = scaffold_project(tmp_path, title="Probe", autoform_ref="A" * 40)

    assert result.unpinned is False
    verify = (tmp_path / ".github/workflows/autoform-verify.yml").read_text(encoding="utf-8")
    assert f'AUTOFORM_REF: "{"a" * 40}"' in verify
