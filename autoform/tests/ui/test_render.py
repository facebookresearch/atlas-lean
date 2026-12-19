from __future__ import annotations

import dataclasses
import errno
import hashlib
import json
import os
import re
import shutil
import stat
import subprocess
import threading
import tracemalloc
import unicodedata
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from pathlib import Path
from types import SimpleNamespace

import pytest

import autoform_cli._repository as repository_module
import autoform_cli.audit as audit_module
import autoform_cli.lean as lean_module
import autoform_cli.ui.book_order as book_order_module
import autoform_cli.ui.capture as capture_module
import autoform_cli.ui.page_links as page_links_module
import autoform_cli.ui.render as render_module
import autoform_cli.ui.site_output as site_output_module
from autoform_cli.__main__ import main
from autoform_cli._repository import _normalize_remote
from autoform_cli._tree_snapshot import TreeChangedError, TreeSnapshot
from autoform_cli.audit import audit_blueprint
from autoform_cli.graph import UNREAD_FACTS, Graph, Node, PublicationError, atlas_omissions, load_graph
from autoform_cli.lean import PUBLICATION_MANIFEST, LeanSourceError
from autoform_cli.markdown import blueprint_root
from autoform_cli.status import derive
from autoform_cli.ui import project_map, site_index
from autoform_cli.ui.book_order import _dependency_sorted
from autoform_cli.ui.render import render_site
from autoform_cli.ui.titles import _first_h1
from tests.facts_fixture import edit_annotated, write_annotated
from tests.test_lean_sources import _git_commit
from tests.unexaminable import unexaminable


#: Every file the project map can write, relative to the output.
_MAP_FILES = (
    *(f"{project_map.MAP_DIRECTORY}/{name}.json" for name in ("index", "search", "relations")),
    *(f"{project_map.MAP_DIRECTORY}/parts/{shard:02x}.json" for shard in range(project_map.SHARDS)),
)


def publication_source_revision(blueprint_dir: Path) -> str:
    """The source hash render stores in ``publication.json``."""

    return render_module._source_revision(render_module._capture_blueprint(blueprint_root(blueprint_dir))[0])


def _decoded_relations(index: dict) -> list[list[object]]:
    """The catalog's relations with each endpoint, a position in its node array, read as that node's id."""
    identifiers = [node["id"] for node in index["nodes"]]
    return [[identifiers[row[0]], identifiers[row[1]], *row[2:]] for row in index.get("relations", [])]


def _project(tmp_path: Path) -> Path:
    project = tmp_path / "project"
    roadmap = project / "blueprint" / "roadmap"
    roadmap.mkdir(parents=True)
    (project / "Project").mkdir()
    (project / "Project" / "Basic.lean").write_text(
        "namespace Project\n\ndef Base : Nat := 0\n\ntheorem top : True := trivial\n\nend Project\n",
        encoding="utf-8",
    )
    (project / "blueprint" / "README.md").write_text(
        "---\nkind: blueprint\n---\n\n# Overview\n\n- [Roadmap](roadmap/README.md)\n",
        encoding="utf-8",
    )
    (roadmap / "README.md").write_text(
        "---\n---\n\n# Roadmap\n\n"
        "This chapter develops the base object before the main result.\n\n"
        "## Definitions\n\n- [Base](base.md)\n\n"
        "## Results\n\n- [Top](top.md)\n",
        encoding="utf-8",
    )
    write_annotated(
        roadmap / "base.md",
        "---\ndeclaration: def\nstatement: formalized\nlean: Project.Base\n---\n\n"
        "# Base\n\nThe base object.\n\n## Depends on\n\nThis node has no prerequisites.\n",
    )
    write_annotated(
        roadmap / "top.md",
        "---\ndeclaration: theorem\nstatement: formalized\nproof: formalized\n"
        "lean: Project.top\ndiscussion: 42\n---\n\n"
        "# Top\n\nThe main result.\n\n## Sources\n\n- [Paper](../sources.md)\n\n"
        "## Depends on\n\n- [Base](base.md)\n",
    )
    coverage = project / "blueprint" / "coverage" / "README.md"
    coverage.parent.mkdir(exist_ok=True)
    coverage.write_text(
        "# Coverage\n\n"
        "| Area | Coverage | Evidence |\n"
        "| --- | --- | --- |\n"
        "| Project scope | MAPPED | Source audit pending |\n",
        encoding="utf-8",
    )
    return project


_REPOSITORY = "https://github.com/owner/repo"


def _commit_project(project: Path) -> str:
    subprocess.run(["git", "init", "-q"], cwd=project, check=True)
    return _git_commit(project, "fixture")


def _render(tmp_path: Path, **kwargs):
    project = _project(tmp_path)
    _commit_project(project)
    report = render_site(project / "blueprint", tmp_path / "out", lean_root=project, **kwargs)
    return project, report


def test_a_caption_names_the_command_after_its_modifiers_or_reads_node() -> None:
    def caption(declaration: str | None) -> str:
        return site_index._declaration_label(SimpleNamespace(catalog=None, declaration=declaration))

    assert [caption(word) for word in ("irreducible_def", "public def", "noncomputable  Opaque", "functor", None)] == [
        "Definition", "Definition", "Definition", "Functor", "Node"
    ]


def test_unplaced_statements_use_an_explicit_fallback_section(tmp_path: Path) -> None:
    project = _project(tmp_path)
    roadmap = project / "blueprint/roadmap"
    (roadmap / "README.md").write_text(
        "# Roadmap\n\nOpening prose.\n\n## Results\n\n- [Top](top.md)\n",
        encoding="utf-8",
    )

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    # Top, placed, then base in the section for the statements no slot places.
    assert _catalog_order(tmp_path / "out", "top", "base") == ["top", "base"]


def test_authored_slots_override_dependency_order_for_book_flow(tmp_path: Path) -> None:
    project = _project(tmp_path)
    roadmap = project / "blueprint/roadmap"
    (roadmap / "README.md").write_text(
        "# Roadmap\n\n## Reading order\n\n- [Top](top.md)\n- [Base](base.md)\n",
        encoding="utf-8",
    )

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    assert _catalog_order(tmp_path / "out", "top", "base") == ["top", "base"]


def test_catalog_slot_with_bracketed_inline_code_is_absorbed(
    tmp_path: Path,
) -> None:
    project = _project(tmp_path)
    sources = project / "blueprint/sources"
    sources.mkdir()
    (sources / "catalog.md").write_text("# Project.Basic declarations\n", encoding="utf-8")
    write_annotated(
        project / "blueprint/roadmap/catalog.md",
        "---\ncatalog: module\nlean: Project.Base\nstatement: formalized\n"
        "proof: formalized\n---\n\n# Existing module on `[0,1]^n`\n\n"
        "A checked inventory with bracketed mathematics in its title.\n\n"
        "## Sources\n\n- [Declaration ledger](../sources/catalog.md)\n",
    )
    roadmap = project / "blueprint/roadmap/README.md"
    roadmap.write_text(
        roadmap.read_text(encoding="utf-8")
        + "\n## Existing modules\n\n"
        "- [Existing module on `[0,1]^n`](catalog.md)\n",
        encoding="utf-8",
    )
    coverage = project / "blueprint/coverage/README.md"
    coverage.write_text(
        coverage.read_text(encoding="utf-8")
        + "| Existing module | INVENTORIED | [Catalog](../roadmap/catalog.md) |\n",
        encoding="utf-8",
    )

    render_site(project / "blueprint", tmp_path / "out")

    # The slot places the catalog after the statements, on the roadmap's page, not in a section of its own.
    catalog = {node["id"]: node for node in _index(tmp_path / "out")["nodes"]}["catalog"]
    assert catalog["catalog"] == "module" and catalog["route"] == "../roadmap/index.html#catalog"
    assert _catalog_order(tmp_path / "out", "base", "top", "catalog") == ["base", "top", "catalog"]


def test_an_unclassified_catalog_warning_names_the_contract_once(tmp_path: Path) -> None:
    """A coverage-role issue with no line already names the contract.

    A catalog that no INVENTORIED row reaches has no contract line to cite,
    and its warning read "coverage contract: coverage contract leaves ...".
    """
    project = _project(tmp_path)
    sources = project / "blueprint/sources"
    sources.mkdir()
    (sources / "catalog.md").write_text("# Project.Base declarations\n", encoding="utf-8")
    write_annotated(
        project / "blueprint/roadmap/catalog.md",
        "---\ncatalog: module\n---\n\n"
        "# Existing module\n\nA module inventory that no coverage row reaches.\n\n"
        "## Sources\n\n- [Declaration ledger](../sources/catalog.md)\n",
    )

    report = render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    assert report.warnings == [
        "coverage contract leaves 1 catalog article outside INVENTORIED evidence "
        "(roadmap/catalog.md); link each inventory area directly or through a containing roadmap article"
    ]


def test_render_refuses_while_frontmatter_holds_facts_and_keeps_the_last_site(tmp_path: Path) -> None:
    """A site built without the facts would publish their articles with none, so render writes nothing."""
    project = _project(tmp_path)
    out = tmp_path / "out"
    render_site(project / "blueprint", out, lean_root=project)
    before = {path: path.read_bytes() for path in out.rglob("*") if path.is_file()}
    old = project / "blueprint/roadmap/old.md"
    old.write_text("---\ndeclaration: theorem\n---\n\n# Old\n\nA result.\n", encoding="utf-8")

    with pytest.raises(PublicationError) as refused:
        render_site(project / "blueprint", out, lean_root=project)

    assert refused.value.issues == (
        f"render writes no site that would show articles without their facts: {UNREAD_FACTS} (1): old",
    )
    assert {path: path.read_bytes() for path in out.rglob("*") if path.is_file()} == before


@pytest.mark.parametrize("folder", ["sources", "roadmap", "templates"])
def test_coverage_evidence_in_an_unpublished_folder(tmp_path: Path, folder: str) -> None:
    """Below sources/, a decomposed area's evidence pointing into an
    unpublished folder keeps its text, with the warning check gives, as any
    link there does (#593), and so does evidence in templates/, which audit
    accepts (#670). Below roadmap/ it stops render, which names the folder as
    unpublished, as audit does, rather than the file as missing."""
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    (blueprint / folder / "drafts").mkdir(parents=True)
    (blueprint / folder / "drafts/README.md").write_text("---\npublished: false\n---\n\n# Drafts\n", encoding="utf-8")
    (blueprint / folder / "drafts/idea.md").write_text("# Idea\n", encoding="utf-8")
    (blueprint / "coverage/README.md").write_text(
        "# Coverage\n\n| Area | Coverage | Evidence |\n| --- | --- | --- |\n"
        f"| Top | DECOMPOSED | [Top](../roadmap/top.md), from [the idea](../{folder}/drafts/idea.md). |\n",
        encoding="utf-8",
    )
    target = f"../{folder}/drafts/idea.md"

    if folder == "roadmap":
        with pytest.raises(PublicationError) as raised:
            render_site(blueprint, tmp_path / "out", lean_root=project)
        assert raised.value.issues == (
            f"coverage contract line 5: coverage link names an unpublished folder, which render omits: {target!r}",
        )
        return
    report = render_site(blueprint, tmp_path / "out", lean_root=project)

    warning = f"coverage/README.md: links to {target!r}, which is hidden or in a folder the site leaves out, so the site keeps only the link's text"
    assert warning in report.warnings
    assert warning in render_module.publication_issues(load_graph(blueprint), blueprint)


@pytest.mark.parametrize(
    ("target", "issue"),
    [
        ("../sources/drafts/idea.md#idea", None),
        ("../sources/drafts/gone.md", "coverage link does not resolve to a file: '../sources/drafts/gone.md'"),
        ("../sources/drafts/idea.md#gone", "coverage link fragment does not resolve: '../sources/drafts/idea.md#gone'"),
        (
            "../sources/drafts/nope/../idea.md",
            "coverage link does not resolve to a file: '../sources/drafts/nope/../idea.md'",
        ),
    ],
    ids=["a-heading-it-has", "a-missing-file", "a-missing-heading", "a-step-back-out-of-a-missing-folder"],
)
def test_coverage_evidence_in_an_unpublished_folder_below_sources_must_resolve(
    tmp_path: Path, target: str, issue: str | None
) -> None:
    """Render leaves the folder out of its copy, yet evidence there must name a
    file the folder holds, and a heading it has, as render required before
    such a folder stayed off the site, and as audit does."""
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    (blueprint / "sources/drafts").mkdir(parents=True)
    (blueprint / "sources/drafts/README.md").write_text("---\npublished: false\n---\n\n# Drafts\n", encoding="utf-8")
    (blueprint / "sources/drafts/idea.md").write_text("# Idea\n", encoding="utf-8")
    (blueprint / "coverage/README.md").write_text(
        "# Coverage\n\n| Area | Coverage | Evidence |\n| --- | --- | --- |\n"
        f"| Top | DECOMPOSED | [Top](../roadmap/top.md), from [the idea]({target}). |\n",
        encoding="utf-8",
    )

    if issue is None:
        render_site(blueprint, tmp_path / "out", lean_root=project)
        return
    with pytest.raises(PublicationError) as raised:
        render_site(blueprint, tmp_path / "out", lean_root=project)
    assert raised.value.issues == (f"coverage contract line 5: {issue}",)


@pytest.mark.parametrize(
    ("readme", "issue"),
    [
        ("---\npublished: off\n---\n\n# Drafts\n", "sources/drafts/README.md:2: 'published' accepts only true or false"),
        ("---\npublished: false\n\n# Drafts\n", "sources/drafts/README.md: unterminated frontmatter"),
        ("published: false\n\n# Drafts\n", "sources/drafts/README.md: sets published outside its frontmatter"),
        (
            "---\ntitle: Drafts\n---\n\npublished: false\n",
            "sources/drafts/README.md: sets published outside its frontmatter",
        ),
        ("---\nPublished: false\n---\n\n# Drafts\n", "sources/drafts/README.md:2: unsupported frontmatter key 'Published'"),
        ("---\npublished: maybe\n---\n\n# Drafts\n", "sources/drafts/README.md:2: 'published' accepts only true or false"),
    ],
    ids=["value", "unterminated", "no-frontmatter", "after-another-key", "key-case", "maybe"],
)
def test_a_sources_readme_whose_published_setting_does_not_parse_is_warned_about(
    tmp_path: Path, readme: str, issue: str
) -> None:
    """Check's graph reads no source note, so render and check warn when a
    README below sources/ fails to keep its folder off the site."""
    project = _with_source_notes(tmp_path)
    blueprint = project / "blueprint"
    (blueprint / "sources/drafts").mkdir()
    (blueprint / "sources/drafts/README.md").write_text(readme, encoding="utf-8")
    (blueprint / "sources/drafts/idea.md").write_text("# Idea\n", encoding="utf-8")

    report = render_site(blueprint, tmp_path / "out", lean_root=project)

    warning = f"{issue}, so the site publishes the folder"
    assert warning in report.warnings
    assert warning in render_module.publication_issues(load_graph(blueprint), blueprint)


@pytest.mark.parametrize(
    ("name", "content", "published"),
    [
        ("sources/README.md", "---\npublished: false\n---\n\n# Kept\n", "the folder"),
        ("sources/README.md", "---\npublished: off\n---\n\n# Kept\n", "the folder"),
        ("sources/README.md", "---\npublish: false\n---\n\n# Kept\n", "the folder"),
        ("sources/README.md", "---\npublished: false # hide it\n---\n\n# Kept\n", "the folder"),
        ("sources/paper.md", "---\npublished: false\n---\n\n# Kept\n", "the note"),
        ("sources/book.markdown", "---\npublished: false\n---\n\n# Kept\n", "the note"),
        ("sources/drafts/readme.md", "published: false\n\n# Kept\n", "the folder"),
        ("sources/drafts/README.markdown", "---\npublished: false\n---\n\n# Kept\n", "the folder"),
        ("sources/paper.md", "---\npublished: off\n---\n\n# Kept\n", "the note"),
        ("sources/notes.md", "# Kept\n\npublished: no\n", None),
        ("sources/book.md", "---\npublished: 2012\n---\n\n# Kept\n", None),
        ("sources/paper.md", "---\npublished: true\n---\n\n# Kept\n", None),
        ("sources/README.md", "---\npublished: true\n---\n\n# Kept\n", None),
    ],
    ids=[
        "sources-readme",
        "sources-readme-value",
        "sources-readme-publish",
        "sources-readme-comment",
        "note",
        "markdown-suffix",
        "lower-case-readme",
        "readme-suffix",
        "note-value",
        "note-text",
        "note-year",
        "note-yes",
        "sources-readme-yes",
    ],
)
def test_published_where_it_takes_no_effect_below_sources_is_warned_about(
    tmp_path: Path, name: str, content: str, published: str | None
) -> None:
    """Only a README.md below sources/ keeps its folder off the site, so a no
    anywhere else there is warned about, whether or not it parses, as is a
    README's publish; a yes, which the site does anyway, a note's text and a
    year in its frontmatter are not."""
    project = _with_source_notes(tmp_path)
    blueprint = project / "blueprint"
    (blueprint / name).parent.mkdir(parents=True, exist_ok=True)
    (blueprint / name).write_text(content, encoding="utf-8")

    report = render_site(blueprint, tmp_path / "out", lean_root=project)

    warnings = [
        f"{name}: published takes effect only in the README.md of a folder below sources/, so the site publishes "
        f"{published}"
    ] if published else []
    assert [warning for warning in report.warnings if "published takes effect" in warning] == warnings
    issues = render_module.publication_issues(load_graph(blueprint), blueprint)
    assert [issue for issue in issues if "published takes effect" in issue] == warnings


@pytest.mark.parametrize(
    ("name", "content"),
    [
        ("sources/drafts/README.md", "# Drafts\n\nPublished 2002 by Springer.\npublished: 2002 by Springer\n"),
        ("sources/drafts/README.md", "# Drafts\n\nTo keep it off the site:\n\n```yaml\npublished: false\n```\n"),
        ("sources/drafts/README.md", "# Drafts\n\n<!-- published: false -->\n"),
        ("sources/README.md", "---\npublished: 2024-05-01\n---\n\n# Sources\n"),
        ("sources/paper.md", "---\npublish: false\n---\n\n# Paper\n"),
    ],
    ids=["a-date-in-the-text", "a-code-example", "a-comment", "a-date-in-the-frontmatter", "obsidian-publish"],
)
def test_a_page_below_sources_that_only_mentions_published_is_not_warned_about(
    tmp_path: Path, name: str, content: str
) -> None:
    """Only a yes or a no reads as the setting where it takes no effect, or
    outside a folder README's frontmatter; a code example or a comment sets
    nothing, and a note's publish key belongs to other tools. None of these is
    warned about."""
    project = _with_source_notes(tmp_path)
    blueprint = project / "blueprint"
    (blueprint / name).parent.mkdir(parents=True, exist_ok=True)
    (blueprint / name).write_text(content, encoding="utf-8")

    report = render_site(blueprint, tmp_path / "out", lean_root=project)

    assert not [warning for warning in report.warnings if "publishes the" in warning]


def test_a_sources_folder_holding_only_an_ignored_unpublished_folder_keeps_the_source_links(tmp_path: Path) -> None:
    """The commit need not hold sources/ when all it holds is a folder that
    stays off the site and a hidden file, so an ignored private folder and an
    ignored .DS_Store there leave the Markdown source links on."""
    project = _project(tmp_path)
    (project / ".gitignore").write_text("blueprint/sources/private/\nblueprint/sources/.DS_Store\n", encoding="utf-8")
    _commit_project(project)
    private = project / "blueprint/sources/private"
    private.mkdir(parents=True)
    (project / "blueprint/sources/.DS_Store").write_bytes(b"\0")
    (private / "README.md").write_text("---\npublished: false\n---\n\n# Private\n", encoding="utf-8")
    (private / "notes.md").write_text("# Notes\n", encoding="utf-8")

    report = render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    assert not any("links were omitted" in warning for warning in report.warnings)
    assert not (tmp_path / "out/sources").exists()


def test_render_leaves_an_unpublished_folder_out(tmp_path: Path) -> None:
    project = _project(tmp_path)
    drafts = project / "blueprint" / "roadmap" / "drafts"
    drafts.mkdir()
    (drafts / "README.md").write_text("---\npublished: false\n---\n\n# Drafts\n", encoding="utf-8")
    idea = drafts / "idea.md"
    idea.write_text("# Idea\n\nAn idea.\n", encoding="utf-8")
    # Nothing in it is refused, since none of it is published.
    (drafts / "scratch.log").write_text("local\n", encoding="utf-8")
    revision = publication_source_revision(project / "blueprint")

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    assert {node["id"] for node in _index(tmp_path / "out")["nodes"]} == {"roadmap", "base", "top"}
    idea.write_text(idea.read_text(encoding="utf-8") + "\nAn edit.\n", encoding="utf-8")
    assert publication_source_revision(project / "blueprint") == revision


@pytest.mark.parametrize(
    ("folder", "authored"),
    [
        ("drafts", "dependencies/chapters/drafts.md"),
        ("drafts", "dependencies/chapters/drafts.md/notes.md"),
        ("part/drafts", "dependencies/scopes/part/drafts.md"),
    ],
    ids=["chapter-page", "folder-at-chapter-page", "scope-page"],
)
def test_check_plans_no_page_for_an_article_in_an_unpublished_folder(
    tmp_path: Path, folder: str, authored: str
) -> None:
    """Render writes no page for a chapter or scope in a folder that says
    published: false, so check says nothing of a file at that page's path,
    which render publishes (#724)."""
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    drafts = blueprint / "roadmap" / folder
    drafts.mkdir(parents=True)
    if folder == "part/drafts":
        (drafts.parent / "README.md").write_text("# Part\n\nA chapter.\n", encoding="utf-8")
    (drafts / "README.md").write_text("---\npublished: false\n---\n\n# Drafts\n\n- [Idea](idea.md)\n", encoding="utf-8")
    (drafts / "idea.md").write_text("---\ndeclaration: lemma\n---\n\n# Idea\n\nAn idea.\n", encoding="utf-8")
    (blueprint / authored).parent.mkdir(parents=True, exist_ok=True)
    (blueprint / authored).write_text("# My own page\n", encoding="utf-8")
    out = tmp_path / "out"

    issues = render_module.publication_issues(load_graph(blueprint), blueprint)
    report = render_site(blueprint, out, lean_root=project)

    assert not [issue for issue in issues if "drafts.md" in issue]
    assert not [warning for warning in report.warnings if "drafts.md" in warning]
    assert not [node for node in _index(out)["nodes"] if "drafts" in node["id"]]


def test_render_does_not_warn_about_atlas_entries_for_unpublished_articles(tmp_path: Path) -> None:
    """Check reads the whole vault and accepts these entries; render, which reads less, accepts them too."""
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    drafts = blueprint / "roadmap" / "drafts"
    drafts.mkdir()
    (drafts / "README.md").write_text("---\npublished: false\n---\n\n# Drafts\n", encoding="utf-8")
    (drafts / "idea.md").write_text("# Idea\n\nAn idea.\n", encoding="utf-8")
    (blueprint / "atlas.json").write_text(
        json.dumps({"schema": "autoform-atlas/v1", "areas": {"Algebra": ["drafts", "drafts/idea", "missing"]}}),
        encoding="utf-8",
    )
    missing = "atlas.json: 'missing' under 'Algebra' is ignored, since no roadmap node has that id"

    report = render_site(blueprint, tmp_path / "out", lean_root=project)

    assert [warning for warning in report.warnings if warning.startswith("atlas.json")] == [missing]
    assert [f"atlas.json: {omission}" for omission in atlas_omissions(load_graph(blueprint))] == [missing]


def test_unresolved_declarations_are_reported_not_linked(tmp_path: Path) -> None:
    project = _project(tmp_path)
    write_annotated(
        project / "blueprint/roadmap/top.md",
        "---\ndeclaration: theorem\nstatement: formalized\nlean: Project.absent\n---\n"
        "\n# Top\n",
    )
    report = render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    assert report.unresolved == ["declaration not found in the Lean sources: top: Project.absent"]


def test_a_declaration_beside_an_earlier_private_twin_is_located_at_the_public_one(tmp_path: Path) -> None:
    project = _project(tmp_path)
    (project / "Project" / "A.lean").write_text("private theorem Project.top : True := trivial\n", encoding="utf-8")

    report = render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    assert report.unresolved == []


def test_a_declaration_defined_twice_is_reported_not_located(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    project = _project(tmp_path)
    (project / "Project" / "A.lean").write_text("theorem Project.top : True := trivial\n", encoding="utf-8")

    report = render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    message = (
        "declaration defined more than once in the Lean sources: top: Project.top "
        "(Project/A.lean:1, Project/Basic.lean:5)"
    )
    assert report.unresolved == [message]
    arguments = ["render", str(project / "blueprint"), "--output", str(tmp_path / "again"), "--require-declarations"]
    assert main([*arguments, "--lean-root", str(project)]) == 1
    assert f"warning: {message}" in capsys.readouterr().out.splitlines()


@pytest.mark.parametrize("destination", ("same", "child", "parent"))
def test_refuses_overlapping_source_and_output(tmp_path: Path, destination: str) -> None:
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    output = {
        "same": blueprint,
        "child": blueprint / "site-src",
        "parent": project,
    }[destination]

    with pytest.raises(PublicationError, match="must be disjoint"):
        render_site(blueprint, output)


@pytest.mark.parametrize(
    ("reason", "message"),
    [
        (None, "Lean sources could not be indexed"),
        (
            "permission denied: Project/Secret.lean",
            "Lean sources could not be indexed: permission denied: Project/Secret.lean",
        ),
    ],
)
def test_render_translates_source_index_io_failure(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, reason: str | None, message: str
) -> None:
    project = _project(tmp_path)

    def fail_linker(root: Path, **kwargs: object):
        if reason is not None:
            raise LeanSourceError(reason)
        raise OSError(f"private host detail: {root}")

    monkeypatch.setattr("autoform_cli.ui.render.snapshot_project_sources", fail_linker)

    with pytest.raises(PublicationError) as error:
        render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    assert error.value.issues == (message,)
    assert str(tmp_path) not in str(error.value)


def test_render_is_deterministic_and_records_a_path_free_manifest(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project = _project(tmp_path)
    _commit_project(project)
    revision = ("0.6.0", "1cf2ca825fec5e6d3303e24374e218bf3e8ab5c1", "")
    monkeypatch.setattr(render_module, "autoform_revision", lambda: revision)
    outputs = [tmp_path / "first", tmp_path / "second"]
    for output in outputs:
        render_site(
            project / "blueprint",
            output,
            lean_root=project,
        )

    def files(root: Path) -> dict[str, bytes]:
        return {
            path.relative_to(root).as_posix(): path.read_bytes()
            for path in sorted(root.rglob("*"))
            if path.is_file()
        }

    first = files(outputs[0])
    assert first == files(outputs[1])
    manifest = json.loads(first[PUBLICATION_MANIFEST])
    assert manifest == {
        "complete": True,
        "coverage": {
            "complete": False,
            "counts": {
                "DECOMPOSED": 0,
                "DEFERRED": 0,
                "INVENTORIED": 0,
                "MAPPED": 1,
                "OUT": 0,
            },
            "schema": "autoform-coverage/v2",
            "source_path": "coverage/README.md",
            "source_sha256": manifest["coverage"]["source_sha256"],
        },
        "autoform": {"version": "0.6.0", "commit": revision[1], "source": None},
        "dependencies": 1,
        "directories": ["dependencies", "dependencies/map", "dependencies/map/data", "dependencies/map/data/parts"],
        "files": manifest["files"],
        # The project has no remote on the web, so no commit is named.
        "git_ref": None,
        "lean_source_revision": manifest["lean_source_revision"],
        "nodes": 3,
        "schema": "autoform-publication/v3",
        "source": "blueprint/roadmap Markdown",
        "source_revision": manifest["source_revision"],
    }
    assert re.fullmatch(r"[0-9a-f]{64}", manifest["source_revision"])
    assert manifest["files"] == {
        path: hashlib.sha256(data).hexdigest() for path, data in first.items() if path != PUBLICATION_MANIFEST
    }
    # Only the data: the catalog and the map's files, no page and no copy of the vault.
    assert set(first) - {PUBLICATION_MANIFEST} == {
        "dependencies/index.json",
        *(f"dependencies/map/data/{name}" for name in ("index.json", "search.json", "relations.json")),
        *(name for name in first if name.startswith("dependencies/map/data/parts/")),
    }
    assert str(tmp_path).encode() not in b"".join(first.values())


class _Distribution:
    """The installed autoform, as importlib.metadata describes it, with *direct_url* as its install record."""

    version = "0.6.0"

    def __init__(self, direct_url: dict[str, object] | str | None, root: Path | None = None) -> None:
        self._direct_url = direct_url
        self._root = root or Path(render_module.__file__).resolve().parents[2]

    def read_text(self, name: str) -> str | None:
        if name != "direct_url.json" or self._direct_url is None:
            return None
        return self._direct_url if isinstance(self._direct_url, str) else json.dumps(self._direct_url)

    def locate_file(self, path: str) -> Path:
        return self._root / path


@pytest.fixture
def revision(monkeypatch: pytest.MonkeyPatch):
    """Call ``autoform_revision`` afresh, as each process does once."""

    def call(direct_url: dict[str, object] | str | None, *, root: Path | None = None) -> tuple[str, str, str]:
        monkeypatch.setattr(
            render_module.importlib.metadata, "distribution", lambda _name: _Distribution(direct_url, root)
        )
        render_module.autoform_revision.cache_clear()
        return render_module.autoform_revision()

    yield call
    render_module.autoform_revision.cache_clear()


def test_the_autoform_revision_is_the_commit_an_install_from_git_records(revision) -> None:
    """`uv tool install` from Git records the commit and the repository it built."""
    commit = "1cf2ca825fec5e6d3303e24374e218bf3e8ab5c1"
    direct_url = {
        "url": "https://github.com/facebookresearch/atlas-lean",
        "vcs_info": {"vcs": "git", "commit_id": commit, "requested_revision": "main"},
        "subdirectory": "autoform",
    }

    assert revision(direct_url) == ("0.6.0", commit, "https://github.com/facebookresearch/atlas-lean.git")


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
    """Code run from another tree, through PYTHONPATH, does not take the install's commit, and an install from a
    checkout records none."""
    commit = "1CF2CA825FEC5E6D3303E24374E218BF3E8AB5C1"
    direct_url = {"url": "https://github.com/o/r.git", "vcs_info": {"vcs": "git", "commit_id": commit}}

    assert revision(direct_url) == ("0.6.0", commit.lower(), "https://github.com/o/r.git")
    assert revision(direct_url, root=tmp_path / "site-packages") == ("0.6.0", "", "")
    assert revision({**direct_url, "vcs_info": {"vcs": "hg", "commit_id": commit}}) == ("0.6.0", "", "")
    assert revision({"url": tmp_path.as_uri(), "dir_info": {"editable": True}}) == ("0.6.0", "", "")


def test_the_autoform_revision_reads_an_unreadable_record_as_no_record(revision, monkeypatch) -> None:
    assert revision("{") == ("0.6.0", "", "")
    assert revision("[" * 100_000) == ("0.6.0", "", "")
    assert revision(None) == ("0.6.0", "", "")

    def missing(_name: str) -> None:
        raise render_module.importlib.metadata.PackageNotFoundError("autoform")

    monkeypatch.setattr(render_module.importlib.metadata, "distribution", missing)
    render_module.autoform_revision.cache_clear()
    assert render_module.autoform_revision() == ("", "", "")


def test_publication_revision_frames_binary_paths_and_contents() -> None:
    def snapshot(files: tuple[tuple[str, bytes], ...]):
        return TreeSnapshot(
            directories=("",),
            files=files,
            symlinks=(),
            special=(),
            omitted=(),
        )

    combined = snapshot((("a", b"x\0b\0y"),))
    split = snapshot((("a", b"x"), ("b", b"y")))

    assert render_module._source_revision(combined) != render_module._source_revision(split)


def test_render_uses_one_capture_when_authored_sources_change_and_restore(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    overview = blueprint / "README.md"
    original = overview.read_bytes()
    output = tmp_path / "out"
    original_write = render_module._write_publication_manifest
    original_graph_pages = render_module.graph_pages.write_graph_data
    changed = False

    def write_manifest(*args, **kwargs) -> None:
        nonlocal changed
        original_write(*args, **kwargs)
        if not changed:  # the first write, before any page exists
            changed = True
            overview.write_bytes(original + b"\nTRANSIENT_ABA\n")

    def write_graph_data(*args, **kwargs):
        overview.write_bytes(original)
        return original_graph_pages(*args, **kwargs)

    monkeypatch.setattr(render_module, "_write_publication_manifest", write_manifest)
    monkeypatch.setattr(render_module.graph_pages, "write_graph_data", write_graph_data)

    render_site(blueprint, output, lean_root=project)

    assert b"TRANSIENT_ABA" not in (output / "dependencies/index.json").read_bytes()
    manifest = json.loads((output / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))
    assert manifest["source_revision"] == publication_source_revision(blueprint)


def test_the_source_revision_of_a_blueprint_behind_a_link_that_cannot_be_read_is_its_own(
    tmp_path: Path, unreadable_link: Callable[[Path, Path | str], None]
) -> None:
    (tmp_path / "real/blueprint/roadmap").mkdir(parents=True)
    (tmp_path / "real/blueprint/roadmap/README.md").write_bytes(b"# Roadmap\n")
    unreadable_link(tmp_path / "via", tmp_path / "real")

    assert publication_source_revision(tmp_path / "via/blueprint") == publication_source_revision(
        tmp_path / "real/blueprint"
    )


def test_an_output_holding_a_blueprint_behind_a_link_that_cannot_be_read_is_refused(
    tmp_path: Path, unreadable_link: Callable[[Path, Path | str], None]
) -> None:
    _project(tmp_path / "real")
    unreadable_link(tmp_path / "via", tmp_path / "real")
    project = tmp_path / "via" / "project"

    with pytest.raises(PublicationError, match="must be disjoint"):
        render_site(project / "blueprint", project)


def test_the_source_revision_of_a_fixed_blueprint_is_pinned(tmp_path: Path) -> None:
    """Every site's publication.json records this hash, so a framing change would change them all."""
    (tmp_path / "blueprint/roadmap").mkdir(parents=True)
    (tmp_path / "blueprint/roadmap/README.md").write_bytes(b"# Roadmap\n")

    assert publication_source_revision(tmp_path / "blueprint") == (
        "04080a4d2406a4444f585fca13b3006f0e670e2ed699911595417c0e83da3e4b"
    )


def test_manifest_records_machine_checkable_coverage_aggregates(tmp_path: Path) -> None:
    project = _project(tmp_path)
    coverage = project / "blueprint/coverage/README.md"
    coverage.write_text(
        "# Coverage\n\n"
        "| Area | Coverage | Evidence |\n"
        "| --- | --- | --- |\n"
        "| Main result | DECOMPOSED | [Roadmap](../roadmap/README.md) |\n"
        "| Corollaries | MAPPED | Source audit pending |\n"
        "| Experiments | OUT | Narrative only |\n",
        encoding="utf-8",
    )
    output = tmp_path / "out"

    render_site(project / "blueprint", output, lean_root=project)

    manifest = json.loads((output / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))
    assert manifest["coverage"] == {
        "complete": False,
        "counts": {
            "DECOMPOSED": 1,
            "DEFERRED": 0,
            "INVENTORIED": 0,
            "MAPPED": 1,
            "OUT": 1,
        },
        "schema": "autoform-coverage/v2",
        "source_path": "coverage/README.md",
        "source_sha256": manifest["coverage"]["source_sha256"],
    }
    assert re.fullmatch(r"[0-9a-f]{64}", manifest["coverage"]["source_sha256"])


def test_render_rejects_invalid_coverage_before_touching_output(tmp_path: Path) -> None:
    project = _project(tmp_path)
    coverage = project / "blueprint/coverage/README.md"
    coverage.write_text("# Coverage\n\nNo table.\n", encoding="utf-8")
    output = tmp_path / "out"
    output.mkdir()
    sentinel = output / "keep.txt"
    sentinel.write_text("owned by user\n", encoding="utf-8")

    with pytest.raises(PublicationError, match="coverage contract has no"):
        render_site(project / "blueprint", output, lean_root=project)

    assert sentinel.read_text(encoding="utf-8") == "owned by user\n"
    assert not (output / PUBLICATION_MANIFEST).exists()


def test_render_refuses_decomposition_evidence_with_a_missing_anchor(tmp_path: Path) -> None:
    project = _project(tmp_path)
    coverage = project / "blueprint/coverage/README.md"
    coverage.write_text(
        "# Coverage\n\n"
        "| Area | Coverage | Evidence |\n"
        "| --- | --- | --- |\n"
        "| Main result | DECOMPOSED | [Results](../roadmap/README.md#absent-section) |\n",
        encoding="utf-8",
    )
    output = tmp_path / "out"

    with pytest.raises(PublicationError, match="fragment does not resolve"):
        render_site(project / "blueprint", output, lean_root=project)

    assert not (output / PUBLICATION_MANIFEST).exists()

    coverage.write_text(
        "# Coverage\n\n"
        "| Area | Coverage | Evidence |\n"
        "| --- | --- | --- |\n"
        "| Main result | DECOMPOSED | [Results](../roadmap/README.md#results) |\n",
        encoding="utf-8",
    )

    render_site(project / "blueprint", output, lean_root=project)

    manifest = json.loads((output / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))
    assert manifest["coverage"]["complete"]


def _tree(root: Path) -> dict[str, bytes]:
    return {path.relative_to(root).as_posix(): path.read_bytes() for path in root.rglob("*") if path.is_file()}


_V2 = '{"complete": true, "schema": "autoform-publication/v2"}'


def _debris(parent: Path) -> list[Path]:
    return sorted(parent.glob(".autoform-publication-*"))


def _published(tmp_path: Path) -> tuple[Path, Path, dict[str, bytes]]:
    project = _project(tmp_path)
    output = tmp_path / "out"
    render_site(project / "blueprint", output, lean_root=project)
    return project, output, _tree(output)


def _manifest(output: Path, text: str) -> None:
    (output / PUBLICATION_MANIFEST).write_text(text, encoding="utf-8")


def _edit(path: Path, old: str, new: str) -> None:
    edit_annotated(path, old, new)


@pytest.mark.parametrize(
    ("tamper", "message"),
    [
        (lambda out: (out / "stale.txt").write_text("user\n"), "untracked or missing files: stale.txt"),
        (lambda out: (out / "dependencies/index.json").write_text("edited\n"), "modified Autoform publication"),
        (lambda out: (out / "dependencies/empty").mkdir(), "untracked or missing directories"),
        (lambda out: _manifest(out, _V2), "file inventory"),
        (lambda out: _manifest(out, _V2.replace("v2", "v3")), "file inventory"),
        (lambda out: _manifest(out, _V2.replace("v2", "v1")), "legacy autoform-publication/v1 site at .* once"),
        (lambda out: _manifest(out, '{"complete": true, "schema": {"$ref": "v3"}}'), "non-Autoform output"),
    ],
)
def test_render_replaces_only_an_exact_owned_publication(tmp_path: Path, tamper, message: str) -> None:
    project, output, _site = _published(tmp_path)
    render_site(project / "blueprint", output, lean_root=project)
    tamper(output)
    before = _tree(output)

    with pytest.raises(PublicationError, match=message):
        render_site(project / "blueprint", output, lean_root=project)

    assert _tree(output) == before
    assert not _debris(tmp_path)


def test_render_replaces_an_exact_v2_publication(tmp_path: Path) -> None:
    """A v2 site records the same file inventory, so render checks and replaces it like a v3 one."""
    project, output, _site = _published(tmp_path)
    manifest = json.loads((output / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))
    _manifest(output, json.dumps({**manifest, "schema": "autoform-publication/v2"}))

    render_site(project / "blueprint", output, lean_root=project)

    replaced = json.loads((output / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))
    assert replaced["schema"] == "autoform-publication/v3"
    assert not _debris(tmp_path)


def test_render_refuses_to_overwrite_an_unowned_directory(tmp_path: Path) -> None:
    project = _project(tmp_path)
    output = tmp_path / "out"
    output.mkdir()
    sentinel = output / "keep.txt"
    sentinel.write_text("user data\n", encoding="utf-8")

    with pytest.raises(PublicationError, match="non-Autoform output directory"):
        render_site(project / "blueprint", output, lean_root=project)

    assert sentinel.read_text(encoding="utf-8") == "user data\n"


def test_render_refuses_an_output_symlink(tmp_path: Path) -> None:
    project = _project(tmp_path)
    target = tmp_path / "target"
    target.mkdir()
    sentinel = target / "keep.txt"
    sentinel.write_text("user data\n", encoding="utf-8")
    output = tmp_path / "out"
    output.symlink_to(target, target_is_directory=True)

    with pytest.raises(PublicationError, match="symlink output directory"):
        render_site(project / "blueprint", output, lean_root=project)

    assert sentinel.read_text(encoding="utf-8") == "user data\n"


def test_render_rejects_symlinks_before_cleaning_an_existing_site(tmp_path: Path) -> None:
    project = _project(tmp_path)
    outside = tmp_path / "private.md"
    outside.write_text("secret\n", encoding="utf-8")
    (project / "blueprint" / "linked.md").symlink_to(outside)
    output = tmp_path / "out"
    output.mkdir()
    sentinel = output / "existing.txt"
    sentinel.write_text("keep\n", encoding="utf-8")

    with pytest.raises(PublicationError, match="refusing symlink.*linked.md"):
        render_site(project / "blueprint", output, lean_root=project)

    assert sentinel.read_text(encoding="utf-8") == "keep\n"


@pytest.mark.parametrize(
    "relative",
    ("task_queue.json", ".autoform/agents_status.json", "sources/dispatcher.log", ".env.local"),
)
def test_render_rejects_operational_or_sensitive_inputs(
    tmp_path: Path, relative: str
) -> None:
    project = _project(tmp_path)
    local = project / "blueprint" / relative
    local.parent.mkdir(parents=True, exist_ok=True)
    local.write_text("private\n", encoding="utf-8")

    with pytest.raises(PublicationError, match="local or sensitive.*" + re.escape(relative)):
        render_site(project / "blueprint", tmp_path / "out", lean_root=project)


def test_render_omits_benign_hidden_files(tmp_path: Path) -> None:
    project = _project(tmp_path)
    (project / "blueprint/.gitignore").write_text("site/\n", encoding="utf-8")

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    assert not (tmp_path / "out/.gitignore").exists()


def test_an_orphaned_implementation_note_does_not_stop_the_render(tmp_path: Path) -> None:
    """Render reads a copy without hidden files; check warns about the note."""
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    notes = blueprint / ".implementation-notes"
    notes.mkdir()
    (notes / "af_0123456789abcdef01234567.md").write_text("Mathlib gap.\n", encoding="utf-8")

    render_site(blueprint, tmp_path / "out", lean_root=project)

    assert not any(b"Mathlib gap." in path.read_bytes() for path in (tmp_path / "out").rglob("*") if path.is_file())


def _with_source_notes(tmp_path: Path) -> Path:
    """A project whose `## Sources` list cites a note under `blueprint/sources`."""
    project = _project(tmp_path)
    sources = project / "blueprint" / "sources"
    sources.mkdir()
    (sources / "paper.md").write_text(
        "---\n---\n\n# Paper\n\nTranscribed statements from the paper.\n", encoding="utf-8"
    )
    write_annotated(
        project / "blueprint" / "roadmap" / "top.md",
        "---\ndeclaration: theorem\nstatement: formalized\nproof: formalized\n"
        "lean: Project.top\n---\n\n"
        "# Top\n\nThe main result.\n\n## Sources\n\n"
        "- [Paper](../sources/paper.md#lemma-3)\n\n"
        "## Depends on\n\n- [Base](base.md)\n",
    )
    return project


@pytest.mark.parametrize(
    ("remote", "expected"),
    [
        ("git@github.com:owner/repo.git", "https://github.com/owner/repo"),
        ("https://github.com/owner/repo.git", "https://github.com/owner/repo"),
        ("https://github.com/owner/repo/", "https://github.com/owner/repo"),
        ("ssh://git@github.com/owner/repo.git", "https://github.com/owner/repo"),
        ("https://user:<password>@github.com/owner/repo.git", None),
        ("https://ci:<token>@git.example.com:8443/group/repo.git", None),
        ("https://github.com/owner/repo.git?access_token=secret", None),
        ("https://github.com/owner/repo.git#secret", None),
        ("/local/path", None),
    ],
)
def test_git_remotes_normalize_to_web_urls(remote: str, expected: str | None) -> None:
    assert _normalize_remote(remote) == expected


def _git_ref(output: Path) -> object:
    return json.loads((output / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))["git_ref"]


def test_the_git_ref_is_the_verified_commit_not_a_mutable_ref(tmp_path: Path) -> None:
    project = _project(tmp_path)
    commit = _commit_project(project)
    output = tmp_path / "out"

    report = render_site(project / "blueprint", output, lean_root=project, repository_url=_REPOSITORY, ref="HEAD")

    assert _git_ref(output) == commit
    assert report.warnings == []


def test_a_symlinked_lean_root_still_gets_a_verified_git_ref(tmp_path: Path) -> None:
    project = _project(tmp_path)
    commit = _commit_project(project)
    alias = tmp_path / "project-alias"
    alias.symlink_to(project, target_is_directory=True)
    output = tmp_path / "out"

    render_site(project / "blueprint", output, lean_root=alias, repository_url=_REPOSITORY, ref=commit)

    assert _git_ref(output) == commit


def test_a_dirty_lean_snapshot_does_not_borrow_the_clean_commit(tmp_path: Path) -> None:
    project = _project(tmp_path)
    commit = _commit_project(project)
    _edit(project / "Project/Basic.lean", "end Project", "end Project\n-- uncommitted")
    output = tmp_path / "out"

    report = render_site(project / "blueprint", output, lean_root=project, repository_url=_REPOSITORY, ref="HEAD")

    assert _git_ref(output) is None
    assert report.warnings == [
        "publication.json names no commit (git_ref) because the captured inputs do not match one verified local Git "
        f"commit: Project/Basic.lean differs from commit {commit[:12]}"
    ]


def _precomposing_git(monkeypatch: pytest.MonkeyPatch) -> None:
    """Run ``git ls-tree`` as macOS Git with ``core.precomposeUnicode`` does: it reads each path it is given composed,
    the spelling it committed, so a name decomposed on disk finds the composed record, which Git prints."""

    run_git = repository_module.run_git

    def precomposing(root, *arguments, **options):
        if arguments and arguments[0] == "ls-tree":
            arguments = tuple(unicodedata.normalize("NFC", argument) for argument in arguments)
        return run_git(root, *arguments, **options)

    monkeypatch.setattr(repository_module, "run_git", precomposing)


_COMPOSED = "Project/Poincar\u00e9.lean"
_DECOMPOSED = "Project/Poincare\u0301.lean"


def _decomposed_project(tmp_path: Path, *, keep_composed: bool = False) -> tuple[Path, str]:
    """A project whose commit holds Poincaré.lean composed, and whose checkout spells it decomposed, as macOS keeps a
    name it was given; with ``keep_composed``, the checkout holds both spellings, as two files."""

    project = _project(tmp_path)
    source = "namespace Project\n\ntheorem poincare : True := trivial\n\nend Project\n"
    (project / _COMPOSED).write_text(source, encoding="utf-8")
    commit = _commit_project(project)
    if not keep_composed:
        (project / _COMPOSED).unlink()
    (project / _DECOMPOSED).write_text(source, encoding="utf-8")
    return project, commit


def test_a_source_git_committed_under_its_composed_spelling_gets_the_git_ref(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project, commit = _decomposed_project(tmp_path)
    _precomposing_git(monkeypatch)
    output = tmp_path / "out"

    report = render_site(project / "blueprint", output, lean_root=project, repository_url=_REPOSITORY, ref="HEAD")

    assert _git_ref(output) == commit
    assert report.warnings == []


def test_a_decomposed_source_whose_bytes_changed_gets_no_git_ref(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    project, commit = _decomposed_project(tmp_path)
    _edit(project / _DECOMPOSED, "end Project", "end Project\n-- uncommitted")
    _precomposing_git(monkeypatch)
    output = tmp_path / "out"

    report = render_site(project / "blueprint", output, lean_root=project, repository_url=_REPOSITORY, ref="HEAD")

    assert _git_ref(output) is None
    assert report.warnings == [
        "publication.json names no commit (git_ref) because the captured inputs do not match one verified local Git "
        f"commit: {_DECOMPOSED} differs from commit {commit[:12]}"
    ]


def test_two_spellings_of_one_committed_source_get_no_git_ref(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """Both files hold the committed bytes, but the commit holds one file: the decomposed spelling could be it only by
    matching the record the composed spelling names exactly, so verification refuses rather than guess."""
    project, commit = _decomposed_project(tmp_path, keep_composed=True)
    _precomposing_git(monkeypatch)
    output = tmp_path / "out"

    report = render_site(project / "blueprint", output, lean_root=project, repository_url=_REPOSITORY, ref="HEAD")

    assert _git_ref(output) is None
    assert report.warnings == [
        "publication.json names no commit (git_ref) because the captured inputs do not match one verified local Git "
        f"commit: {_DECOMPOSED} is not a file in commit {commit[:12]}"
    ]


def test_without_a_repository_on_the_web_there_is_no_git_ref_and_no_warning(tmp_path: Path) -> None:
    project = _project(tmp_path)
    _commit_project(project)  # no origin remote
    output = tmp_path / "out"

    report = render_site(project / "blueprint", output, lean_root=project)

    assert _git_ref(output) is None
    assert report.warnings == []


@pytest.mark.parametrize(
    "layout", ["beside", "inside", "implicit"], ids=["blueprint-beside-the-lean-root", "blueprint-inside-it", "no-lean-root"]
)
def test_a_lean_root_below_the_repository_top_level_gets_a_git_ref(tmp_path: Path, layout: str) -> None:
    repo = tmp_path / "repo"
    repo.mkdir()
    project = _project(repo).rename(repo / "v1")
    if layout == "beside":
        (repo / "docs").mkdir()
        blueprint = (project / "blueprint").rename(repo / "docs" / "blueprint")
    else:
        blueprint = project / "blueprint"
    commit = _commit_project(repo)
    output = tmp_path / "out"

    # Without --lean-root the Lean root is the vault's parent, here v1/.
    lean_root = None if layout == "implicit" else project
    report = render_site(blueprint, output, lean_root=lean_root, repository_url=_REPOSITORY, ref="HEAD")

    assert _git_ref(output) == commit
    assert report.warnings == []


@pytest.mark.parametrize("nested", [False, True], ids=["sibling", "nested-checkout"])
def test_a_blueprint_outside_the_repository_keeps_the_git_ref(tmp_path: Path, nested: bool) -> None:
    project = _project(tmp_path)
    if nested:  # a submodule or a separate clone inside the Lean repository
        subprocess.run(["git", "init", "-q"], cwd=project / "blueprint", check=True)
        _git_commit(project / "blueprint", "notes")
        blueprint = project / "blueprint"
    else:
        blueprint = (project / "blueprint").rename(tmp_path / "notes")
    commit = _commit_project(project)
    output = tmp_path / "out"

    report = render_site(blueprint, output, lean_root=project, repository_url=_REPOSITORY, ref="HEAD")

    assert _git_ref(output) == commit
    assert report.warnings == []


def test_an_uncommitted_blueprint_edit_keeps_the_git_ref_of_the_lean_sources(tmp_path: Path) -> None:
    # Only the Lean sources must match the commit: a pass that rewrites pages before render keeps it.
    project = _project(tmp_path)
    commit = _commit_project(project)
    _edit(project / "blueprint/roadmap/top.md", "The main result.", "The main result, revised.")
    output = tmp_path / "out"

    report = render_site(project / "blueprint", output, lean_root=project, repository_url=_REPOSITORY, ref="HEAD")

    assert _git_ref(output) == commit
    assert report.warnings == []


def test_with_no_lean_source_the_git_ref_needs_the_blueprint_committed(tmp_path: Path) -> None:
    project = _project(tmp_path)
    shutil.rmtree(project / "Project")
    commit = _commit_project(project)
    output = tmp_path / "out"

    render_site(project / "blueprint", output, lean_root=project, repository_url=_REPOSITORY, ref="HEAD")
    assert _git_ref(output) == commit

    _edit(project / "blueprint/roadmap/top.md", "The main result.", "The main result, revised.")
    report = render_site(project / "blueprint", output, lean_root=project, repository_url=_REPOSITORY, ref="HEAD")
    assert _git_ref(output) is None
    assert report.warnings[-1] == (
        "publication.json names no commit (git_ref) because the captured inputs do not match one verified local Git "
        f"commit: blueprint/roadmap/top.md differs from commit {commit[:12]}"
    )


def _legacy_packet(folder: Path, source: str, *, schema: str = "autoform-skeleton-packets/v2") -> None:
    """A packet folder the former skeleton or review command wrote: its manifest and a declaration's copy."""
    kind = schema.split("-")[-1].split("/")[0]
    folder.mkdir(parents=True)
    (folder / "manifest.json").write_text(json.dumps({"kind": kind, kind: [], "schema": schema}), encoding="utf-8")
    (folder / "article.lean").write_text(source, encoding="utf-8")


def test_a_declaration_only_a_legacy_packet_holds_fails_require_declarations(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    project = _project(tmp_path)
    _edit(project / "blueprint/roadmap/top.md", "lean: Project.top", "lean: Project.onlyInPacket")
    copied = "namespace Project\n\ntheorem onlyInPacket : True := trivial\n\nend Project\n"
    _legacy_packet(project / "review-packets", copied)
    # A stage the former commands left beside its destination, without its manifest, is skipped by name.
    stage = project / ".review-packets.autoform-stage-0123456789abcdef"
    stage.mkdir()
    (stage / "article.lean").write_text(copied, encoding="utf-8")

    status = main(["render", str(project / "blueprint"), "--output", str(tmp_path / "out"), "--lean-root",
                   str(project), "--require-declarations"])

    assert status == 1
    assert "warning: declaration not found in the Lean sources: top: Project.onlyInPacket" in capsys.readouterr().out


@pytest.mark.parametrize(
    "schema",
    ["autoform-skeleton-packets/v1", "autoform-skeleton-packets/v2", "autoform-skeleton-passages/v1",
     "autoform-skeleton-passages/v2", "autoform-review-packets/v1"],
)
def test_a_legacy_packet_copy_of_a_declaration_is_no_second_declaration(
    tmp_path: Path, capsys: pytest.CaptureFixture[str], schema: str
) -> None:
    project = _project(tmp_path)
    _legacy_packet(project / "packets", (project / "Project/Basic.lean").read_text(encoding="utf-8"), schema=schema)

    status = main(["render", str(project / "blueprint"), "--output", str(tmp_path / "out"), "--lean-root",
                   str(project), "--require-declarations"])

    output = capsys.readouterr().out
    assert status == 0, output
    assert "more than once" not in output
    assert main(["check", str(project / "blueprint"), "--lean-root", str(project)]) in (0, 1)
    assert "more than once" not in capsys.readouterr().out


def test_a_folder_whose_manifest_is_no_legacy_packet_is_indexed(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    project = _project(tmp_path)
    folder = project / "notes"
    folder.mkdir()
    (folder / "manifest.json").write_text(json.dumps({"kind": "packets", "packets": [], "schema": "other/v1"}),
                                          encoding="utf-8")
    (folder / "Copy.lean").write_text((project / "Project/Basic.lean").read_text(encoding="utf-8"), encoding="utf-8")

    status = main(["render", str(project / "blueprint"), "--output", str(tmp_path / "out"), "--lean-root",
                   str(project), "--require-declarations"])

    assert status == 1
    assert "declaration defined more than once in the Lean sources: top: Project.top" in capsys.readouterr().out


def test_render_and_check_without_site_warnings_print_every_site_warning(tmp_path: Path) -> None:
    """``check --no-site-warnings`` leaves the pages' warnings to render, which
    reads the source notes too (#593), so render prints every warning plain
    check gives."""
    project = _with_source_notes(tmp_path)
    blueprint = project / "blueprint"
    for page in (blueprint / "sources/paper.md", blueprint / "roadmap/README.md"):
        page.write_text(page.read_text(encoding="utf-8") + "\n<b>bold</b>\n", encoding="utf-8")
    _commit_project(project)
    graph = load_graph(blueprint)

    report = render_site(blueprint, tmp_path / "out", lean_root=project)
    issues = render_module.publication_issues(graph, blueprint)

    assert any(issue.startswith("sources/paper.md: ") for issue in report.warnings)
    assert any(issue.startswith("roadmap: ") for issue in report.warnings)
    assert [issue for issue in issues if issue not in report.warnings] == []


def test_a_quote_that_opens_a_title_on_the_site_is_a_warning_check_and_render_share(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """The site reads a quote in a link's destination as opening a title, as
    on trough's quotient-group page, so it links the address up to the quote
    and can hide later links in the title. Check and render name each such
    link, on an article and on a source note alike, and neither exit status
    changes: the page is published as written. A chapter's statement box
    ends the paragraph its slot line sat in, so the link above it takes in
    nothing below, and the item below it is read alone. A note's
    frontmatter is no page text. A chapter's line numbers and reference
    definitions are the page's. A slot line a comment joins text onto holds
    no statement, so it stays in its paragraph."""
    project = _with_source_notes(tmp_path)
    blueprint = project / "blueprint"
    _edit(
        blueprint / "roadmap/top.md",
        "The main result.",
        "The main result is the [first](https://x.org/#f') step,\nthen the [second](https://x.org/#g') one.",
    )
    _edit(
        blueprint / "roadmap/README.md",
        "- [Base](base.md)\n",
        "Intro [c](https://x.org/c'y) and\n- [Base](base.md) <!-- c\n--> then [d](https://x.org/d'w') end.\n",
    )
    _edit(
        blueprint / "roadmap/README.md",
        "## Results\n\n- [Top](top.md)\n",
        "## Results\n\n<!-- a note\nover two lines -->\n"
        "See [it](https://x.org/#i') and the [paper][p] and [that](https://x.org/#t') here.\n\n"
        "The last step is [the plan](https://x.org/#p'):\n- [Top](top.md)\n- [Other](https://x.org/#o'v')\n\n"
        "[p]: https://p.org/paper\n",
    )
    _edit(blueprint / "sources/paper.md", "---\n---\n", "---\nsummary: See [a](x'y) and [b](z'w').\n---\n")
    _edit(
        blueprint / "sources/paper.md",
        "Transcribed statements from the paper.",
        "See [the paper](https://example.org/paper'v2').",
    )
    warnings = [
        "roadmap: line 10: a quote in the destination of [c](…/c'y) opens a title on the site, so it links …/c and "
        "shows the text to line 12 as that link's title, hiding the links [Base] and [d]; put the destination in <…>, "
        "or write the quote as %27",
        "roadmap: line 18: a quote in the destination of [it](…#i') opens a title on the site, so it links …#i and "
        "shows the text to line 18 as that link's title, hiding the links [paper] and [that]; put the destination in "
        "<…>, or write the quote as %27",
        "roadmap: line 22: a quote in the destination of [Other](…#o'v') opens a title on the site, so it links "
        "…#o; put the destination in <…>, or write each quote as %27",
        "top: line 3: a quote in the destination of [first](…#f') opens a title on the site, so it links …#f and "
        "shows the text to line 4 as that link's title, hiding the link [second]; put the destination in <…>, or "
        "write the quote as %27",
        "sources/paper.md: line 7: a quote in the destination of [the paper](…/paper'v2') opens a title on the site, "
        "so it links …/paper; put the destination in <…>, or write each quote as %27",
    ]
    _commit_project(project)

    report = render_site(blueprint, tmp_path / "out", lean_root=project)

    assert [warning for warning in report.warnings if "opens a title" in warning] == warnings
    issues = render_module.publication_issues(load_graph(blueprint), blueprint)
    assert [issue for issue in issues if "opens a title" in issue] == warnings
    assert main(["check", str(blueprint)]) == 0
    printed = capsys.readouterr().out.splitlines()
    assert [line for line in printed if "opens a title" in line] == [f"warning: {warning}" for warning in warnings]


def test_a_slot_after_a_byte_order_mark_ends_its_list_as_a_statement(tmp_path: Path) -> None:
    """Render sets a statement on a chapter's first line, a slot after a
    byte-order mark, so the line indented below it is code on the site, not
    that list item's text, and its quote opens no title."""
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    (blueprint / "roadmap/README.md").write_text(
        "\ufeff- [Base](base.md)\n    then [s](https://x.org/s'd') end.\n\n# Roadmap\n\n"
        "More [t](https://x.org/t'd') end.\n\n## Results\n\n- [Top](top.md)\n",
        encoding="utf-8",
    )

    issues = render_module.publication_issues(load_graph(blueprint), blueprint)

    assert [issue for issue in issues if "opens a title" in issue] == [
        "roadmap: line 6: a quote in the destination of [t](…/t'd') opens a title on the site, so it links …/t; put "
        "the destination in <…>, or write each quote as %27"
    ]


def test_a_bracket_in_the_text_does_not_widen_a_link(tmp_path: Path) -> None:
    """A link label could reach back to an earlier "[" on its line, so an image
    after a citation was published as text, and a dropped link's half-open
    interval lost its own bracket instead of the link's. Links are read as the
    site reads them: a label's brackets come in pairs; code, math and escaped
    brackets hold no link syntax; and an angle-bracketed target may hold spaces."""
    from autoform_cli.ui.page_links import _rewrite_links

    blueprint = tmp_path / "blueprint"
    kept = "Write `[Top](../../Project/Top.lean)` for a link.\n"
    text = kept + (
        # An image of a file outside the blueprint keeps only its text; one read
        # into a link from an earlier "[" would leave its own "![" behind.
        "See [1] and ![outside figure](../../figures/f.png) here.\n"
        "See [note ![fig](../../figures/f.png) too.\n"
        "Proof of [continuity on $[0,1)$](../../Project/Top.lean#L5).\n"
        "Cited in [Lemma [3]](../../Project/Top.lean).\n"
        "A [half-open \\[0,1) range](../../Project/Top.lean) here.\n"
        "Data in [the table](<../../data/a b.csv>).\n"
    )

    rewritten = _rewrite_links(
        text,
        source_dir=blueprint / "sources",
        page=tmp_path / "out/sources/paper.md",
        blueprint=blueprint,
        destination=tmp_path / "out",
        node_sources={},
        targets={},
    )

    assert rewritten == kept + (
        "See [1] and outside figure here.\n"
        "See [note fig too.\n"
        "Proof of continuity on $[0,1)$.\n"
        "Cited in Lemma [3].\n"
        "A half-open \\[0,1) range here.\n"
        "Data in the table.\n"
    )


@pytest.mark.parametrize(
    ("text", "expected"),
    [
        # A destination on the next line moves where it stands, after a quote's marker, which is no target, and an
        # image the site leaves out keeps its text, as on one line.
        ("> See [the paper](\n> https://example.org/paper).\n", "> See [the paper](\n> https://example.org/paper).\n"),
        ("> See [X](\n> x.md).\n", "> See [X](\n> #x).\n"),
        ("See ![the figure](\n../drafts/f.png) now.\nNext.\n", "See the figure now.\nNext.\n"),
        # A title on the next line goes, but not its line, so every later line keeps its number.
        ('See [X](x.md\n  "The X") here.\nNext.\n', "See [X](#x\n) here.\nNext.\n"),
        ("[two\nlines]: ../drafts/idea.md\nNext.\n", "\n\nNext.\n"),
        # In a paragraph a list marker is text, and a label the line above takes for its target defines nothing.
        (
            "See [a][n].\n\nText\n- [n]:\n  ../drafts/idea.md\n\nNext.\n",
            "See [a][n].\n\nText\n- [n]:\n  ../drafts/idea.md\n\nNext.\n",
        ),
        (
            "See [N][n] and [A][a].\n\n[a]:\n[n]:\n  ../drafts/idea.md\n",
            "See [N][n] and [A][a].\n\n[a]:\ntheorems/[n]:\n  ../drafts/idea.md\n",
        ),
        # The site reads no definition whose label holds a bracket.
        ("[a [b\nc]: ../drafts/idea.md\n\nNext.\n", "[a [b\nc]: ../drafts/idea.md\n\nNext.\n"),
        # A backtick in a comment, which the page never reads, pairs with none on the next line.
        ("See <!-- a ` tick --> [X](x.md) and\nmore ` text.\n", "See <!-- a ` tick --> [X](#x) and\nmore ` text.\n"),
        # A definition that goes takes its title, and a reference link that used it keeps only its text: wrapped,
        # with its second label below it, inside an inline link's text, or where its text would start a heading.
        ('[i]: ../drafts/idea.md\n  "Idea"\nNext.\n', "\n\nNext.\n"),
        ("> See [the\n> notes][n] now.\n>\n> [n]: ../drafts/idea.md\n", "> See the\n> notes now.\n>\n> \n"),
        ("> See [the notes]\n> [n] now.\n\n[n]: ../drafts/idea.md\n", "> See the notes now.\n\n\n"),
        (
            "Fixed in\n[#724][n] last week, and [a reference in [a link][n]](x.md).\n\n[n]: ../drafts/idea.md\n",
            "Fixed in\n\\#724 last week, and [a reference in a link](#x).\n\n\n",
        ),
    ],
    ids=[
        "quoted-url", "quoted-article", "image-below", "title-below", "two-line-label", "listed-label-in-a-paragraph",
        "label-taken-for-a-target", "bracket-label", "comment-tick",
        "definition-title-goes", "quoted-wrapped-reference", "second-label-below", "reference-in-a-link",
    ],
)
def test_a_block_is_rewritten_in_its_own_lines(tmp_path: Path, text: str, expected: str) -> None:
    """A body hoisted onto its chapter's page, one folder up, has its links rewritten a block at a time."""
    from autoform_cli.ui.page_links import _rewrite_links

    blueprint = tmp_path / "blueprint"
    source_dir = blueprint / "roadmap" / "ch" / "theorems"
    page = tmp_path / "out" / "roadmap" / "ch" / "README.md"

    rewritten = _rewrite_links(
        text,
        source_dir=source_dir,
        page=page,
        blueprint=blueprint,
        destination=tmp_path / "out",
        node_sources={(source_dir / "x.md").resolve(): "ch/theorems/x"},
        targets={"ch/theorems/x": (page, "x")},
        unpublished=(blueprint / "roadmap" / "ch" / "drafts",),
    )

    assert rewritten == expected


def _count_relative_links(monkeypatch: pytest.MonkeyPatch) -> list[Path]:
    """Record the target of every `relative_link` call render makes."""
    calls: list[Path] = []
    relative_link = page_links_module.relative_link

    def counting(target: Path, output: Path, link_extension: str) -> str:
        calls.append(target)
        return relative_link(target, output, link_extension)

    monkeypatch.setattr(page_links_module, "relative_link", counting)
    return calls


def test_node_links_resolve_each_target_page_once(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """Building a link per node resolved paths on disk once per node on every
    page, which made render time grow with the square of the node count."""
    from autoform_cli.ui.page_links import _anchored_links

    chapter, other, page = tmp_path / "a.md", tmp_path / "b" / "README.md", tmp_path / "page.md"
    targets = {f"a/{index}": (chapter, f"n{index}") for index in range(20)}
    targets["b"] = (other, "")
    targets["here"] = (page, "self")
    calls = _count_relative_links(monkeypatch)
    resolved: list[Path] = []
    resolve = Path.resolve

    def counting_resolve(self: Path, strict: bool = False) -> Path:
        resolved.append(self)
        return resolve(self, strict)

    monkeypatch.setattr(Path, "resolve", counting_resolve)

    links = _anchored_links(targets, page)

    # A page reads only the nodes it shows, so nothing is linked before then,
    # and reading one node links only its own target page.
    assert calls == resolved == []
    assert links["a/7"] == "a.html#n7"
    assert calls == [chapter]
    assert links["b"] == "b/index.html"
    assert links["here"] == "#self"
    assert dict(links) == {
        **{f"a/{index}": f"a.html#n{index}" for index in range(20)},
        "b": "b/index.html",
        "here": "#self",
    }
    assert sorted(calls) == [chapter, other]
    # Once to compare it with the current page, once inside relative_link.
    assert resolved.count(chapter) <= 2
    # The catalog copies only the links it asks for.
    assert page_links_module._node_links(targets, page, ("a/2", "a/2", "b")) == {"a/2": "a.html#n2", "b": "b/index.html"}


def test_a_render_resolves_each_path_once_and_forgets_it_afterwards(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """Pages and nodes are resolved many times in one render, so resolving_once
    remembers each spelling until the block ends; a nested block shares it."""
    from autoform_cli._fs import resolve, resolving_once

    page = tmp_path / "page.md"
    resolved: list[Path] = []
    original = Path.resolve

    def counting_resolve(self: Path, strict: bool = False) -> Path:
        resolved.append(self)
        return original(self, strict)

    monkeypatch.setattr(Path, "resolve", counting_resolve)

    with resolving_once():
        assert resolve(page) == resolve(page) == original(page)
        with resolving_once():
            assert resolve(page) == original(page)
        assert resolved == [page]
    assert resolve(page) == original(page)
    assert resolved == [page, page]


def test_a_later_render_sees_a_link_retargeted_after_an_earlier_one(tmp_path: Path) -> None:
    from autoform_cli._fs import resolve, resolving_once

    (tmp_path / "a").mkdir()
    (tmp_path / "b").mkdir()
    link = tmp_path / "link"
    try:
        link.symlink_to(tmp_path / "a", target_is_directory=True)
    except OSError:
        pytest.skip("symlinks are unavailable")

    with resolving_once():
        assert resolve(link / "page.md") == (tmp_path / "a").resolve() / "page.md"
    link.unlink()
    link.symlink_to(tmp_path / "b", target_is_directory=True)
    with resolving_once():
        assert resolve(link / "page.md") == (tmp_path / "b").resolve() / "page.md"


def test_rewriting_a_page_links_only_the_nodes_it_names(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """A page uses the few node links it contains, so rewriting it should not
    build a link for every node in the graph."""
    from autoform_cli.ui.page_links import _rewrite_links

    blueprint, destination = tmp_path / "blueprint", tmp_path / "out"
    source_dir = blueprint / "roadmap"
    source_dir.mkdir(parents=True)
    chapter, other, page = destination / "a.md", destination / "b.md", destination / "page.md"
    targets = {"a/x": (chapter, "x"), "a/z": (chapter, "z"), "b/y": (other, "y")}
    node_sources = {
        (source_dir / "x.md").resolve(): "a/x",
        (source_dir / "z.md").resolve(): "a/z",
        (source_dir / "y.md").resolve(): "b/y",
    }
    calls = _count_relative_links(monkeypatch)

    def rewrite(text: str) -> str:
        return _rewrite_links(
            text,
            source_dir=source_dir,
            page=page,
            blueprint=blueprint,
            destination=destination,
            node_sources=node_sources,
            targets=targets,
        )

    assert rewrite("Plain prose.\n") == "Plain prose.\n"
    assert calls == []
    assert rewrite("See [X](x.md).\n") == "See [X](a.md#x).\n"
    assert calls == [chapter]
    calls.clear()
    assert (
        rewrite("See [X on `[0,1]^n`](x.md).\n")
        == "See [X on `[0,1]^n`](a.md#x).\n"
    )
    assert calls == [chapter]
    calls.clear()
    # Two nodes on the same chapter page cost one link to it, not one each.
    assert rewrite("[X](x.md), [Z](z.md)\n") == "[X](a.md#x), [Z](a.md#z)\n"
    assert calls == [chapter]


def test_an_escaped_link_destination_is_resolved_as_the_site_reads_it(tmp_path: Path) -> None:
    """Read with its backslash, `[Base](base\\_lemma.md)` named no article, and
    its chapter page linked a file the site does not publish. The site keeps
    the backslashes in math and in a reference definition, and so does render."""
    from autoform_cli.ui.page_links import _rewrite_links

    blueprint, destination = tmp_path / "blueprint", tmp_path / "out"
    source_dir = blueprint / "roadmap"
    chapter = destination / "roadmap/README.md"

    def rewrite(text: str) -> str:
        return _rewrite_links(
            text,
            source_dir=source_dir,
            page=chapter,
            blueprint=blueprint,
            destination=destination,
            node_sources={(source_dir / "base_lemma.md").resolve(): "base_lemma"},
            targets={"base_lemma": (chapter, "base_lemma")},
            left_out=frozenset({(source_dir / "fig_a.svg").resolve()}),
        )

    assert rewrite(r"[Base](base\_lemma.md), [it](<base\_lemma.md>)") == "[Base](#base_lemma), [it](#base_lemma)"
    assert rewrite(r"Drawn in ![the figure](fig\_a.svg).") == "Drawn in the figure."
    # A link that does not move stays as written.
    assert rewrite(r"See [the chapter](../other\_ch/README.md).") == r"See [the chapter](../other\_ch/README.md)."
    assert rewrite("[b]: base\\_lemma.md\n") == "[b]: base\\_lemma.md\n"
    # A code span over a line break is one span, as on the site, so the link after it is read too;
    # masked a line at a time, its closing backtick and the next one held the destination.
    assert rewrite("See `a\nb` and [Base](base\\_lemma.md) or `c`.\n") == "See `a\nb` and [Base](#base_lemma) or `c`.\n"
    # Only an angle-bracketed destination can hold math: a bare one ends at its mask's blanks.
    # Python-Markdown escapes no %.
    line = r"[math](<\(b\_c\)\_d\%.md>)"
    match = page_links_module._MARKDOWN_LINK.search(page_links_module._link_mask(line))
    assert page_links_module._inline_destination(line, match) == r"<\(b\_c\)_d\%.md>"


def test_a_display_formula_is_published_as_written(tmp_path: Path) -> None:
    """The site reads a block from `$$`, `\\[` or `\\begin` to its closing delimiter as one
    formula, whose brackets are TeX. Render moved a leaf's `(n)` there as a link's destination,
    and cut `[a](../hidden/n)` down to its text."""
    from autoform_cli.ui.page_links import _rewrite_links

    blueprint, destination = tmp_path / "blueprint", tmp_path / "out"
    dropped: list[str] = []

    def rewrite(text: str) -> str:
        return _rewrite_links(
            text,
            source_dir=blueprint / "roadmap/definitions",
            page=destination / "roadmap/README.md",
            blueprint=blueprint,
            destination=destination,
            node_sources={},
            targets={},
            unpublished=((blueprint / "roadmap/hidden").resolve(),),
            dropped=dropped,
        )

    for formula in (
        "$$\nS_f[\\alpha, \\beta](n) = 1\n$$\n",
        "\\[\nS[a](../hidden/n)\n\\]\n",
        "\\begin{align}\nS[a](n) &= 1\n\\end{align}\n",
    ):
        assert rewrite(formula) == formula
    assert dropped == []
    # A formula that carries on a paragraph is text on the site, so its link moves.
    assert rewrite("Text\n$$\n[a](b.md)\n$$\n") == "Text\n$$\n[a](definitions/b.md)\n$$\n"


def test_the_catalog_names_each_article_s_scope_and_route_without_a_full_graph(tmp_path: Path) -> None:
    """The catalog asks for every route at once, and each row names the smallest scope that holds it."""
    from autoform_cli.ui.graph_pages import scope_page_path, write_graph_data

    project = _project(tmp_path)
    graph = load_graph(project / "blueprint")
    destination = tmp_path / "out"
    requested: list[tuple[Path, tuple[str, ...]]] = []

    def node_links(page: Path, node_ids) -> dict[str, str]:
        selected = tuple(node_ids)
        requested.append((page, selected))
        return {node_id: f"roadmap.html#{node_id}" for node_id in selected}

    written = write_graph_data(graph, derive(graph), destination, node_links=node_links)

    assert requested == [(destination.resolve() / "dependencies/index.json", tuple(graph.nodes))]
    assert written[0] == destination.resolve() / "dependencies/index.json" and all(path.is_file() for path in written)
    pages = {
        node_id: scope_page_path(destination, node_id, parent=graph.nodes[node_id].parent)
        for node_id in ("base", "top")
    }
    assert len(set(pages.values())) == 1
    assert pages["base"] == destination / "dependencies/chapters/roadmap.md"
    index = json.loads((destination / "dependencies/index.json").read_text(encoding="utf-8"))
    assert index["schema"] == "autoform-dag-search/v1"
    assert {node["id"] for node in index["nodes"]} == {"roadmap", "base", "top"}
    assert {node["route"] for node in index["nodes"] if node["id"] in pages} == {"roadmap.html#base", "roadmap.html#top"}
    # No explorer page, payload or map page: only the data.
    assert {path.relative_to(destination.resolve()).as_posix() for path in written} <= {
        "dependencies/index.json", *_MAP_FILES
    }
    assert sorted(path.relative_to(destination).as_posix() for path in destination.rglob("*") if path.is_file()) == sorted(
        path.relative_to(destination.resolve()).as_posix() for path in written
    )


def _book_order_project(tmp_path: Path) -> Path:
    """A zeta(7)-shaped book: chapters zeta, alpha, then the irrationality
    proof, which comes first by path but the roadmap lists last. Each chapter
    lists its second result before its first."""
    project = _project(tmp_path)
    roadmap = project / "blueprint/roadmap"
    (roadmap / "README.md").write_text(
        "---\n---\n\n# Roadmap\n\n## Chapters\n\n"
        "- [Zeta](zeta/README.md)\n- [Alpha](alpha/README.md)\n- [Irrationality proof](irrationality-proof/README.md)\n",
        encoding="utf-8",
    )
    for name in ("base.md", "top.md"):
        (roadmap / name).unlink()
    for chapter, title, depends in (
        ("zeta", "Zeta", ""),
        ("alpha", "Alpha", ""),
        ("irrationality-proof", "Irrationality proof", "- [Zeta](../zeta/first.md)\n- [Alpha](../alpha/first.md)\n"),
    ):
        (roadmap / chapter).mkdir()
        (roadmap / chapter / "README.md").write_text(
            f"---\n---\n\n# {title}\n\n## Results\n\n- [Second](second.md)\n- [First](first.md)\n",
            encoding="utf-8",
        )
        write_annotated(
            roadmap / chapter / "first.md",
            f"---\ndeclaration: theorem\n---\n\n# {title} first\n\nA result.\n\n## Depends on\n\n"
            f"{depends or 'This node has no prerequisites.'}\n",
        )
        write_annotated(
            roadmap / chapter / "second.md",
            f"---\ndeclaration: theorem\n---\n\n# {title} second\n\nAnother result.\n",
        )
    return project


def test_the_search_index_follows_the_book_order(tmp_path: Path) -> None:
    project = _book_order_project(tmp_path)
    out = tmp_path / "out"

    render_site(project / "blueprint", out, lean_root=project)

    index = json.loads((out / "dependencies/index.json").read_text(encoding="utf-8"))
    ids = [node["id"] for node in index["nodes"]]
    scopes = list(dict.fromkeys(node["scope"] for node in index["nodes"] if node["scope"] != "roadmap"))
    assert scopes == ["zeta", "alpha", "irrationality-proof"]
    assert ids.index("zeta/second") < ids.index("zeta/first")
    # Reordering the nodes keeps every relation on the same two articles.
    graph = load_graph(project / "blueprint")
    assert {tuple(row[:2]) for row in _decoded_relations(index)} == {
        (source, node.id) for node in graph.nodes.values() for source in node.dependencies
    }


def test_render_reads_each_page_of_the_book_once_for_its_order(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    project = _book_order_project(tmp_path)
    read: list[Path] = []
    book_links = book_order_module._book_links

    def counted(source: Path, blueprint: Path, targets: object) -> list[Path]:
        read.append(source)
        return book_links(source, blueprint, targets)

    monkeypatch.setattr(book_order_module, "_book_links", counted)
    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    # The search index and SUMMARY.md share one walk.
    assert read and len(read) == len(set(read))


def _summary_chapters(out: Path) -> list[str]:
    """The folders whose page the book published, in the order it read them, as the catalog lists them."""
    return [
        node["id"] for node in _index(out)["nodes"]
        if node.get("route", "").endswith(f"/{node['id']}/index.html") and node["id"] != "roadmap"
    ]


def _index(out: Path) -> dict:
    return json.loads((out / "dependencies/index.json").read_text(encoding="utf-8"))


def _catalog_order(out: Path, *node_ids: str) -> list[str]:
    """*node_ids* in the order the catalog lists them."""
    return [node["id"] for node in _index(out)["nodes"] if node["id"] in node_ids]


def test_a_commented_out_link_leaves_the_book_order_alone(tmp_path: Path) -> None:
    """Issue #535: the book read links inside HTML comments, so a commented-out
    link, on its own lines or beside another link, moved its chapter forward."""
    project = _book_order_project(tmp_path)
    roadmap = project / "blueprint/roadmap/README.md"
    proof = "[Irrationality proof](irrationality-proof/README.md)"
    roadmap.write_text(
        roadmap.read_text(encoding="utf-8")
        .replace("## Chapters\n\n", f"## Chapters\n\n<!--\n- {proof}\n-->\n\n")
        .replace("- [Zeta](zeta/README.md)\n", f"- [Zeta](zeta/README.md) <!-- {proof} -->\n"),
        encoding="utf-8",
    )
    out = tmp_path / "out"

    render_site(project / "blueprint", out, lean_root=project)

    assert _summary_chapters(out) == ["zeta", "alpha", "irrationality-proof"]


def test_a_comment_opener_in_code_hides_no_link_from_the_book_order(tmp_path: Path) -> None:
    """Review of #540: reading the page's comments as the graph does, a `<!--`
    in a code span hid every link up to a later comment, and the book fell back
    to path order."""
    project = _book_order_project(tmp_path)
    roadmap = project / "blueprint/roadmap/README.md"
    authored = roadmap.read_text(encoding="utf-8")
    aside = "## Chapters\n\nHide a line with `<!--` before it.\n\n"
    roadmap.write_text(authored.replace("## Chapters\n\n", aside) + "\n<!-- TODO -->\n", encoding="utf-8")
    out = tmp_path / "out"

    render_site(project / "blueprint", out, lean_root=project)

    assert _summary_chapters(out) == ["zeta", "alpha", "irrationality-proof"]


def test_a_chapter_link_whose_text_wraps_places_its_chapter(tmp_path: Path) -> None:
    """Read a line at a time, the link placed nothing, and zeta fell to the end of the book."""
    project = _book_order_project(tmp_path)
    _edit(
        project / "blueprint/roadmap/README.md", "- [Zeta](zeta/README.md)", "- [The zeta\n  chapter](zeta/README.md)"
    )
    out = tmp_path / "out"

    render_site(project / "blueprint", out, lean_root=project)

    assert _summary_chapters(out) == ["zeta", "alpha", "irrationality-proof"]


@pytest.mark.parametrize(
    ("contents", "section", "chapters"),
    (
        # The roadmap lists alpha's section but never alpha itself.
        (
            "- [Zeta](zeta/README.md)\n- [Beta](alpha/beta/README.md)\n"
            "- [Irrationality proof](irrationality-proof/README.md)\n",
            "alpha/beta",
            ["zeta", "alpha", "alpha/beta", "irrationality-proof"],
        ),
        # The roadmap lists one of alpha's results but never alpha itself.
        (
            "- [Zeta](zeta/README.md)\n- [Alpha second](alpha/second.md)\n"
            "- [Irrationality proof](irrationality-proof/README.md)\n",
            "alpha/beta",
            ["zeta", "alpha", "alpha/beta", "irrationality-proof"],
        ),
        # A shortcut into the proof comes first, but the chapter's own link decides.
        (
            "New: [beta](irrationality-proof/beta/README.md).\n\n- [Zeta](zeta/README.md)\n"
            "- [Alpha](alpha/README.md)\n- [Irrationality proof](irrationality-proof/README.md)\n",
            "irrationality-proof/beta",
            ["zeta", "alpha", "irrationality-proof", "irrationality-proof/beta"],
        ),
    ),
)
def test_a_chapter_linked_only_through_its_sections_reads_at_that_link(
    tmp_path: Path, contents: str, section: str, chapters: list[str]
) -> None:
    project = _book_order_project(tmp_path)
    roadmap = project / "blueprint/roadmap"
    (roadmap / "README.md").write_text(f"---\n---\n\n# Roadmap\n\n{contents}", encoding="utf-8")
    (roadmap / section).mkdir()
    (roadmap / section / "README.md").write_text("---\n---\n\n# Beta\n\nA section.\n", encoding="utf-8")
    out = tmp_path / "out"

    render_site(project / "blueprint", out, lean_root=project)

    assert _summary_chapters(out) == chapters


@pytest.mark.parametrize(
    ("alpha_depends", "chapters"),
    (
        # The proof rests on alpha and omega, so it reads after both.
        ("", ["zeta", "alpha", "omega", "irrationality-proof"]),
        # Alpha and the proof also rest on each other; omega is free, then the
        # cycle is broken by id.
        ("- [Proof](../irrationality-proof/second.md)\n", ["zeta", "omega", "alpha", "irrationality-proof"]),
    ),
)
def test_unlinked_chapters_read_after_the_chapters_they_rest_on(
    tmp_path: Path, alpha_depends: str, chapters: list[str]
) -> None:
    project = _book_order_project(tmp_path)
    roadmap = project / "blueprint/roadmap"
    (roadmap / "README.md").write_text("---\n---\n\n# Roadmap\n\n- [Zeta](zeta/README.md)\n", encoding="utf-8")
    (roadmap / "omega").mkdir()
    (roadmap / "omega/README.md").write_text("---\n---\n\n# Omega\n\n- [First](first.md)\n", encoding="utf-8")
    write_annotated(
        roadmap / "omega/first.md",
        "---\ndeclaration: theorem\n---\n\n# Omega first\n\nA result.\n",
    )
    proof = roadmap / "irrationality-proof/first.md"
    proof.write_text(
        proof.read_text(encoding="utf-8").rstrip() + "\n- [Omega](../omega/first.md)\n", encoding="utf-8"
    )
    if alpha_depends:
        second = roadmap / "alpha/second.md"
        second.write_text(
            second.read_text(encoding="utf-8") + f"\n## Depends on\n\n{alpha_depends}", encoding="utf-8"
        )
    out = tmp_path / "out"

    render_site(project / "blueprint", out, lean_root=project)

    assert _summary_chapters(out) == chapters


def test_a_cycle_releases_a_sibling_on_it_not_one_waiting_behind_it() -> None:
    # A rests on C; B and C rest on each other.
    assert _dependency_sorted(["A", "B", "C"], {"C": {"A", "B"}, "B": {"C"}}) == ["B", "C", "A"]


@pytest.mark.parametrize(
    "variant",
    ("as-written", "landing-shortcut", "only-zeta-linked", "no-landing-page", "unlinked-scope", "unlisted-result"),
)
def test_the_reading_order_runs_down_each_page_and_across_chapters(tmp_path: Path, variant: str) -> None:
    """A landing-page shortcut does not reorder the book. A page or result
    its parent does not list follows the listed ones, as one run."""
    project = _book_order_project(tmp_path)
    blueprint = project / "blueprint"
    roadmap = blueprint / "roadmap"
    pages = ["zeta", "alpha", "irrationality-proof"]
    theorem = "---\ndeclaration: theorem\n---\n\n# {}\n\nA result.\n"
    if variant == "landing-shortcut":
        (blueprint / "README.md").write_text(
            "---\nkind: blueprint\n---\n\n# Overview\n\nNew: [the proof](roadmap/irrationality-proof/README.md).\n\n"
            "- [Roadmap](roadmap/README.md)\n",
            encoding="utf-8",
        )
    elif variant == "only-zeta-linked":
        (roadmap / "README.md").write_text("---\n---\n\n# Roadmap\n\n- [Zeta](zeta/README.md)\n", encoding="utf-8")
    elif variant == "no-landing-page":
        (blueprint / "README.md").unlink()
    elif variant == "unlinked-scope":
        (roadmap / "zeta/beta").mkdir()
        (roadmap / "zeta/beta/README.md").write_text(
            "---\n---\n\n# Beta\n\n- [B2](b2.md)\n- [B1](b1.md)\n", encoding="utf-8"
        )
        for name in ("b1", "b2"):
            write_annotated(roadmap / "zeta/beta" / f"{name}.md", theorem.format(name))
        pages.insert(1, "zeta/beta")
    elif variant == "unlisted-result":
        write_annotated(roadmap / "zeta/third.md", theorem.format("Zeta third"))
    out = tmp_path / "out"

    render_site(blueprint, out, lean_root=project)

    # The catalog lists the statements in the order the pages place them: each page lists its second result first,
    # and one a page does not list follows the ones it does.
    statements = [
        f"{page}/{name}"
        for page in pages
        for name in (["b2", "b1"] if page == "zeta/beta" else ["second", "first"])
        + (["third"] if page == "zeta" and variant == "unlisted-result" else [])
    ]
    assert _catalog_order(out, *statements) == statements
    if variant == "landing-shortcut":
        # The book reads in order: the shortcut does not move it.
        assert _summary_chapters(out) == ["zeta", "alpha", "irrationality-proof"]


def test_nodes_on_pages_outside_the_book_follow_one_page_at_a_time(tmp_path: Path) -> None:
    """Dependency order interleaves the two pages; each still reads as one run."""
    first, second = tmp_path / "p.md", tmp_path / "q.md"
    nodes = {
        "x1": Node("x1", "x1", first, ()),
        "x2": Node("x2", "x2", first, ("y1",)),
        "y1": Node("y1", "y1", second, ()),
        "y2": Node("y2", "y2", second, ()),
    }
    targets = {node_id: (node.path, node_id) for node_id, node in nodes.items()}
    positions = {"x1": 0, "x2": 1, "y1": 0, "y2": 1}

    order = render_module._reading_order(Graph(tmp_path, nodes), targets, [], positions)

    assert order == ["x1", "x2", "y1", "y2"]


def test_a_root_article_and_search_share_its_generated_canonical_book_route(tmp_path: Path) -> None:
    """Even without an authored contents page, search opens the generated full
    chapter and exact theorem anchor, not a second explorer-only page."""
    project = _project(tmp_path)
    (project / "blueprint/roadmap/README.md").unlink()
    out = tmp_path / "out"

    render_site(project / "blueprint", out, lean_root=project)

    index = json.loads((out / "dependencies/index.json").read_text(encoding="utf-8"))
    top = {node["id"]: node for node in index["nodes"]}["top"]
    assert "url" not in top  # Its route reaches the statement; no context link is repeated.
    assert top["route"] == "../roadmap/index.html#top"
    assert top["scope"] == "roadmap"


def test_a_node_that_is_the_current_page_links_as_a_bare_fragment(tmp_path: Path) -> None:
    """A container article has no anchor of its own, and an empty href would
    drop the link, so its own page links to the top of itself."""
    from autoform_cli.ui.page_links import _anchored_links

    page = tmp_path / "chapter" / "README.md"

    assert _anchored_links({"chapter": (page, ""), "chapter/x": (page, "x")}, page) == {
        "chapter": "#",
        "chapter/x": "#x",
    }


def test_finder_metadata_does_not_block_replacing_an_owned_publication(tmp_path: Path) -> None:
    project, output, _site = _published(tmp_path)
    # ._* is the extended-attribute file macOS writes beside a file on a non-APFS volume.
    finder_files = [output / ".DS_Store", output / "dependencies" / ".DS_Store", output / "._publication.json"]
    for path in finder_files:
        path.write_bytes(b"\x00\x00\x00\x01Bud1")

    render_site(project / "blueprint", output, lean_root=project)

    assert not any(path.exists() for path in finder_files)
    assert not _debris(tmp_path)


def test_metadata_files_macos_deletes_with_their_file_do_not_stop_the_deletion(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project, output, _site = _published(tmp_path)
    finder_files = [output / "._publication.json", output / "dependencies" / "._index.json"]
    for path in finder_files:
        path.write_bytes(b"\x00\x05\x16\x07")
    unlink = os.unlink

    def gone_already(path, *, dir_fd=None) -> None:  # the kernel removed it with its file
        unlink(path, dir_fd=dir_fd)
        if os.path.basename(path).startswith("._"):
            raise FileNotFoundError(errno.ENOENT, os.strerror(errno.ENOENT), path)

    monkeypatch.setattr(render_module.os, "unlink", gone_already)
    report = render_site(project / "blueprint", output, lean_root=project)

    assert report.warnings == []
    assert not any(path.exists() for path in finder_files)
    assert not _debris(tmp_path)


def test_a_manifest_that_lists_macos_metadata_still_replaces(tmp_path: Path) -> None:
    # An extended attribute set on a staged file, on a volume without native
    # ones, becomes a ._ file that the manifest then lists.
    project, output, _site = _published(tmp_path)
    manifest = json.loads((output / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))
    manifest["files"]["._README.md"] = hashlib.sha256(b"\x00\x05\x16\x07").hexdigest()
    _manifest(output, json.dumps(manifest))
    (output / "._README.md").write_bytes(b"\x00\x05\x16\x07")

    render_site(project / "blueprint", output, lean_root=project)

    assert not (output / "._README.md").exists()
    assert not _debris(tmp_path)


@pytest.mark.parametrize("finder", [None, "file", "directory"])
def test_render_installs_into_an_existing_empty_directory(tmp_path: Path, finder: str | None) -> None:
    project = _project(tmp_path)
    output = tmp_path / "out"
    output.mkdir()
    if finder == "file":  # what Finder leaves in a folder emptied by hand
        (output / ".DS_Store").write_bytes(b"\x00\x00\x00\x01Bud1")
    elif finder == "directory":
        (output / ".DS_Store").mkdir()
        with pytest.raises(PublicationError, match="non-Autoform output directory"):
            render_site(project / "blueprint", output, lean_root=project)
        return

    render_site(project / "blueprint", output, lean_root=project)

    assert json.loads((output / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))["complete"]
    assert not (output / ".DS_Store").exists()
    assert not _debris(tmp_path)


def test_checking_the_output_site_hashes_its_files_without_holding_them(tmp_path: Path) -> None:
    project = _project(tmp_path)
    output = tmp_path / "out"
    render_site(project / "blueprint", output, lean_root=project)
    # A large file the manifest lists, as a large project's catalog is.
    large = os.urandom(8 * 1024 * 1024)
    (output / "dependencies/index.json").write_bytes(large)
    manifest = json.loads((output / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))
    manifest["files"]["dependencies/index.json"] = hashlib.sha256(large).hexdigest()
    (output / PUBLICATION_MANIFEST).write_text(json.dumps(manifest), encoding="utf-8")

    tracemalloc.start()
    try:
        render_module._destination_state(output)
        _, peak = tracemalloc.get_traced_memory()
    finally:
        tracemalloc.stop()

    # Read whole, the 8 MiB file would be held at once, as would read(n)'s 8 MiB
    # manifest buffer; chunked reads hold at most two read chunks at a time.
    assert peak < 4 * 1024 * 1024


def test_a_failed_render_leaves_the_previous_site_and_no_debris(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project, output, site = _published(tmp_path)
    render_pages = render_module._write_data

    def fail_after_writing(*args, **kwargs):
        render_pages(*args, **kwargs)
        raise OSError(errno.ENOSPC, "No space left on device")

    monkeypatch.setattr(render_module, "_write_data", fail_after_writing)

    with pytest.raises(PublicationError, match="No space left on device; output was not changed"):
        render_site(project / "blueprint", output, lean_root=project)

    assert _tree(output) == site
    assert not _debris(tmp_path)


def test_a_site_whose_manifest_outgrew_the_old_limit_is_still_replaced(tmp_path: Path) -> None:
    # The manifest lists every site file, so it grows with the project; render
    # once refused to read one past 8 MiB and so to replace its own site.
    project, output, _site = _published(tmp_path)
    manifest = json.loads((output / "publication.json").read_text(encoding="utf-8"))
    manifest["padding"] = "x" * (8 * 1024 * 1024)
    (output / "publication.json").write_text(json.dumps(manifest), encoding="utf-8")

    render_site(project / "blueprint", output, lean_root=project)

    assert "padding" not in json.loads((output / "publication.json").read_text(encoding="utf-8"))
    assert not _debris(tmp_path)


@pytest.mark.parametrize(
    ("refused", "message"),
    [
        ("exchange", "is a mount point or in use; output was not changed"),
        ("backup", "Permission denied; output was not changed"),
        ("install", "Permission denied; output was not changed"),
    ],
)
def test_a_refused_commit_keeps_the_site_and_leaves_no_debris(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, refused: str, message: str
) -> None:
    project, output, site = _published(tmp_path)
    backup = site_output_module._backup(output)
    rename = os.rename

    def exchange(first: Path, second: Path) -> None:
        code = errno.EBUSY if refused == "exchange" else errno.ENOTSUP
        raise OSError(code, os.strerror(code))

    def refuse(source, target) -> None:
        if (refused == "backup" and Path(target) == backup) or (
            refused == "install" and Path(target) == output and Path(source) != backup
        ):
            raise OSError(errno.EACCES, os.strerror(errno.EACCES))
        rename(source, target)

    monkeypatch.setattr(site_output_module, "_exchange", exchange)
    monkeypatch.setattr(render_module.os, "rename", refuse)

    with pytest.raises(PublicationError, match=message):
        render_site(project / "blueprint", output, lean_root=project)

    assert _tree(output) == site
    assert not _debris(tmp_path)


@pytest.mark.parametrize("failure", [OSError(errno.EIO, "Input/output error"), KeyboardInterrupt()])
def test_an_uncertain_commit_keeps_the_previous_site(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, failure: BaseException
) -> None:
    project, output, site = _published(tmp_path)
    exchange = site_output_module._exchange

    def swap_then_fail(first: Path, second: Path) -> None:
        exchange(first, second)
        raise failure

    monkeypatch.setattr(site_output_module, "_exchange", swap_then_fail)

    with pytest.raises((PublicationError, KeyboardInterrupt)) as error:
        render_site(project / "blueprint", output, lean_root=project)

    [kept] = _debris(tmp_path)
    assert _tree(kept) == site
    assert isinstance(failure, KeyboardInterrupt) or f"{kept} may hold the previous site" in str(error.value)


@pytest.mark.parametrize("installed", [True, False])
def test_a_render_that_loses_a_race_refuses(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, installed: bool
) -> None:
    project = _project(tmp_path)
    output = tmp_path / "out"
    if installed:
        render_site(project / "blueprint", output, lean_root=project)
    render_pages = render_module._write_data

    def race(*args, **kwargs):
        report = render_pages(*args, **kwargs)
        output.mkdir(exist_ok=True)
        (output / "README.md").write_text("written meanwhile\n", encoding="utf-8")
        return report

    monkeypatch.setattr(render_module, "_write_data", race)

    with pytest.raises(PublicationError, match="changed during publication|refusing to overwrite"):
        render_site(project / "blueprint", output, lean_root=project)

    assert (output / "README.md").read_text(encoding="utf-8") == "written meanwhile\n"
    assert not _debris(tmp_path)


@pytest.mark.skipif(
    not hasattr(os, "geteuid") or os.geteuid() == 0,
    reason="root ignores directory write permission",
)
def test_an_unwritable_output_parent_is_reported_not_a_traceback(tmp_path: Path) -> None:
    project = _project(tmp_path)
    parent = tmp_path / "readonly"
    output = parent / "out"
    output.mkdir(parents=True)
    parent.chmod(0o555)
    try:
        with pytest.raises(PublicationError, match="needs write access to the output"):
            render_site(project / "blueprint", output, lean_root=project)
    finally:
        parent.chmod(0o755)

    assert not any(output.iterdir())


@pytest.mark.skipif(
    not hasattr(os, "geteuid") or os.geteuid() == 0,
    reason="root ignores directory read permission",
)
def test_an_output_parent_that_cannot_be_read_still_publishes(tmp_path: Path) -> None:
    project = _project(tmp_path)
    parent = tmp_path / "dropbox"
    parent.mkdir()
    output = parent / "out"
    parent.chmod(0o300)  # write and search, no read
    try:
        render_site(project / "blueprint", output, lean_root=project)
        render_site(project / "blueprint", output, lean_root=project)
    finally:
        parent.chmod(0o755)

    assert json.loads((output / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))["complete"]
    assert not _debris(parent)


def test_a_ctrl_c_after_the_fallback_install_keeps_the_new_site(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project, output, site = _published(tmp_path)
    _edit(project / "blueprint/roadmap/top.md", "The main result.", "Revised.")
    rename = os.rename

    def unsupported(first: Path, second: Path) -> None:
        raise OSError(errno.ENOTSUP, os.strerror(errno.ENOTSUP))

    def interrupt_after_install(source, target) -> None:
        rename(source, target)
        if Path(target) == output and Path(source).name.startswith(site_output_module._STAGE_PREFIX):
            raise KeyboardInterrupt

    monkeypatch.setattr(site_output_module, "_exchange", unsupported)
    monkeypatch.setattr(render_module.os, "rename", interrupt_after_install)
    with pytest.raises(KeyboardInterrupt):
        render_site(project / "blueprint", output, lean_root=project)
    monkeypatch.undo()

    assert json.loads((output / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))["source_revision"] == (
        publication_source_revision(project / "blueprint")
    )
    assert _tree(site_output_module._backup(output)) == site
    render_site(project / "blueprint", output, lean_root=project)  # retires the backup
    assert not _debris(tmp_path)


@pytest.mark.parametrize("code", sorted(site_output_module._UNSUPPORTED))
def test_without_an_atomic_exchange_render_replaces_through_a_backup(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, code: int
) -> None:
    project, output, _site = _published(tmp_path)
    _edit(project / "blueprint/roadmap/top.md", "The main result.", "Revised.")

    def unsupported(first: Path, second: Path) -> None:
        raise OSError(code, os.strerror(code))

    monkeypatch.setattr(site_output_module, "_exchange", unsupported)
    render_site(project / "blueprint", output, lean_root=project)

    assert json.loads((output / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))["source_revision"] == (
        publication_source_revision(project / "blueprint")
    )
    assert not _debris(tmp_path)


def test_the_next_render_finishes_an_interrupted_backup_commit(tmp_path: Path) -> None:
    project, output, site = _published(tmp_path)
    backup = site_output_module._backup(output)
    coverage = project / "blueprint/coverage/README.md"
    contract = coverage.read_text(encoding="utf-8")
    coverage.write_text("# Coverage\n", encoding="utf-8")
    for empty_output in (False, True):  # killed between the two renames; maybe an empty output since
        output.rename(backup)
        if empty_output:
            output.mkdir()
        with pytest.raises(PublicationError, match="coverage contract"):
            render_site(project / "blueprint", output, lean_root=project)
        assert _tree(output) == site and not backup.exists()

    coverage.write_text(contract, encoding="utf-8")
    shutil.copytree(output, backup)  # killed after the second rename instead
    render_site(project / "blueprint", output, lean_root=project)
    assert _tree(output) == site and not _debris(tmp_path)

    shutil.copytree(output, backup)
    (backup / "README.md").write_text("edited\n", encoding="utf-8")
    with pytest.raises(PublicationError, match="could not recover the previous site at .*by hand"):
        render_site(project / "blueprint", output, lean_root=project)
    assert (backup / "README.md").read_text(encoding="utf-8") == "edited\n" and _tree(output) == site


def test_a_partly_deleted_backup_does_not_block_the_render(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project, output, site = _published(tmp_path)
    shutil.copytree(output, site_output_module._backup(output))  # killed after the second rename
    remove_tree = site_output_module._remove_tree
    removed: list[Path] = []

    def busy_once(path: Path) -> None:
        removed.append(path)
        if len(removed) == 1:  # the retired backup
            raise OSError(errno.EBUSY, os.strerror(errno.EBUSY))
        remove_tree(path)

    monkeypatch.setattr(site_output_module, "_remove_tree", busy_once)
    report = render_site(project / "blueprint", output, lean_root=project)

    assert (
        f"the previous site at {removed[0]} was only partly deleted: {os.strerror(errno.EBUSY)}; "
        "remove the rest by hand"
    ) in report.warnings
    assert _tree(output) == site


def test_a_file_saved_into_the_replaced_site_during_deletion_is_kept(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project, output, _site = _published(tmp_path)
    rmtree = shutil.rmtree
    saved: list[Path] = []

    def save_meanwhile(path, *args, **kwargs) -> None:  # an editor whose cwd was the old output
        rmtree(path, *args, **kwargs)
        parent = Path(path).parent
        if not saved and parent.name.startswith(site_output_module._STAGE_PREFIX):
            saved.append(parent / "notes.md")
            saved[0].write_text("draft\n", encoding="utf-8")

    monkeypatch.setattr(site_output_module.shutil, "rmtree", save_meanwhile)
    report = render_site(project / "blueprint", output, lean_root=project)

    assert saved[0].read_text(encoding="utf-8") == "draft\n"
    assert any(f"{saved[0].parent} was only partly deleted" in warning for warning in report.warnings)


def test_an_output_inside_the_vault_under_another_spelling_is_refused(tmp_path: Path) -> None:
    project = _project(tmp_path)
    if not (project / "BLUEPRINT").is_dir():
        pytest.skip("filesystem is case-sensitive")

    with pytest.raises(PublicationError, match="must be disjoint"):
        render_site(project / "blueprint", project / "BLUEPRINT" / "site", lean_root=project)

    assert not (project / "blueprint" / "site").exists()


def test_a_capable_filesystem_swaps_the_site_in_one_step(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project, output, _site = _published(tmp_path)
    renames = []
    rename = os.rename
    monkeypatch.setattr(render_module.os, "rename", lambda *args: (renames.append(args), rename(*args)))

    render_site(project / "blueprint", output, lean_root=project)

    assert renames == []


def test_render_fsyncs_the_new_site_and_its_parent(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    fsync = os.fsync
    synced: set[tuple[int, int]] = set()

    def record(descriptor: int) -> None:
        metadata = os.fstat(descriptor)
        synced.add((metadata.st_dev, metadata.st_ino))
        fsync(descriptor)

    monkeypatch.setattr(render_module.os, "fsync", record)
    _render(tmp_path)

    output = tmp_path / "out"
    published = [tmp_path, output, *output.rglob("*")]
    assert [path for path in published if (path.stat().st_dev, path.stat().st_ino) not in synced] == []


def test_published_modes_follow_the_umask(tmp_path: Path) -> None:
    project = _project(tmp_path)
    output = tmp_path / "out"
    previous = os.umask(0o027)
    try:
        render_site(project / "blueprint", output, lean_root=project)
    finally:
        os.umask(previous)

    published = [output, *output.rglob("*")]
    assert {stat.S_IMODE(path.stat().st_mode) for path in published if path.is_dir()} == {0o750}
    assert {stat.S_IMODE(path.stat().st_mode) for path in published if path.is_file()} == {0o640}


def test_metadata_only_changes_during_a_render_do_not_fail_it(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project, output, _site = _published(tmp_path)
    render_pages = render_module._write_data

    def touch(*args, **kwargs):
        report = render_pages(*args, **kwargs)
        for path in (output / "dependencies/index.json", project / "blueprint/README.md", project / "Project/Basic.lean"):
            os.utime(path)
        return report

    monkeypatch.setattr(render_module, "_write_data", touch)

    assert render_site(project / "blueprint", output, lean_root=project).warnings == []


def test_renders_into_sibling_outputs_wait_for_each_other_instead_of_failing(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project = _project(tmp_path)
    barrier = threading.Barrier(2)
    locked_parent = site_output_module._locked_parent

    def together(parent: Path):
        barrier.wait(timeout=30)
        return locked_parent(parent)

    monkeypatch.setattr(site_output_module, "_locked_parent", together)
    outputs = [tmp_path / "public/a", tmp_path / "public/b"]
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(lambda output: render_site(project / "blueprint", output, lean_root=project), outputs))

    assert all((output / PUBLICATION_MANIFEST).is_file() for output in outputs)
    assert not _debris(tmp_path / "public")


def test_a_commit_lock_held_past_the_deadline_names_the_parent(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    import fcntl

    project = _project(tmp_path)
    output = tmp_path / "out"
    monkeypatch.setattr(site_output_module, "_PUBLICATION_LOCK_WAIT_SECONDS", 0.2)
    holder = os.open(tmp_path, os.O_RDONLY)
    try:
        fcntl.flock(holder, fcntl.LOCK_EX)
        with pytest.raises(PublicationError, match="kept the output parent .* locked"):
            render_site(project / "blueprint", output, lean_root=project)
    finally:
        os.close(holder)

    assert not output.exists()
    assert not _debris(tmp_path)


@pytest.mark.skipif(
    not hasattr(os, "geteuid") or os.geteuid() == 0,
    reason="root ignores directory read permission",
)
def test_render_accepts_an_ancestor_that_grants_search_but_not_read(tmp_path: Path) -> None:
    home = tmp_path / "home"
    project = _project(home / "alice")
    output = project / "site-src"
    home.chmod(0o311)
    try:
        render_site(project / "blueprint", output, lean_root=project)
        render_site(project / "blueprint", output, lean_root=project)
    finally:
        home.chmod(0o755)

    assert json.loads((output / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))["complete"]
    assert not _debris(project)


def test_output_must_have_an_ordinary_final_component(tmp_path: Path) -> None:
    project = _project(tmp_path)

    with pytest.raises(PublicationError, match="ordinary directory"):
        render_site(project / "blueprint", tmp_path / "child" / "..", lean_root=project)

    assert not (tmp_path / "child").exists()


def test_blueprint_paths_that_differ_only_in_case_are_refused(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project = _project(tmp_path)
    bind = capture_module.bind_directory_tree

    @contextmanager
    def with_a_case_alias(*args, **kwargs):  # what a case-sensitive volume can hold
        with bind(*args, **kwargs) as tree:
            snapshot = tree.capture()
        files = (*snapshot.files, ("roadmap/TOP.md", b"# Top\n"))
        yield SimpleNamespace(capture=lambda: dataclasses.replace(snapshot, files=files))

    monkeypatch.setattr(capture_module, "bind_directory_tree", with_a_case_alias)

    with pytest.raises(PublicationError, match="roadmap/TOP.md and roadmap/top.md: they differ only in case"):
        render_site(project / "blueprint", tmp_path / "out", lean_root=project)
    assert not (tmp_path / "out").exists()


def test_lasting_capture_failures_name_their_cause(tmp_path: Path) -> None:
    project = _project(tmp_path)

    with pytest.raises(PublicationError, match="blueprint directory does not exist"):
        render_site(project / "bluepirnt", tmp_path / "out", lean_root=project)
    with pytest.raises(PublicationError, match="Lean root does not exist or is not a directory"):
        render_site(project / "blueprint", tmp_path / "out", lean_root=project / "nope")

    alias = project / "Project/Alias.lean"
    alias.symlink_to(project / "Project/Basic.lean")
    with pytest.raises(PublicationError, match="unsafe Lean source Project/Alias.lean: symbolic links"):
        render_site(project / "blueprint", tmp_path / "out", lean_root=project)
    alias.unlink()

    if hasattr(os, "geteuid") and os.geteuid() != 0:
        secret = project / "blueprint/roadmap/secret.md"
        secret.write_text("# Secret\n", encoding="utf-8")
        secret.chmod(0)
        try:
            with pytest.raises(PublicationError, match="permission denied: roadmap/secret.md"):
                render_site(project / "blueprint", tmp_path / "out", lean_root=project)
        finally:
            secret.unlink()

    os.mkfifo(project / "blueprint/roadmap/trap.md")
    with pytest.raises(PublicationError, match=r"trap\.md: named pipe"):
        render_site(project / "blueprint", tmp_path / "out", lean_root=project)
    assert not (tmp_path / "out").exists()


def test_a_blueprint_that_cannot_be_examined_is_not_called_missing(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # From Python 3.14, is_dir() gives False for a path it cannot examine, which said the blueprint
    # did not exist. Before 3.14 it raised out of render with a traceback.
    project = _project(tmp_path)
    unexaminable(monkeypatch, project / "blueprint")

    with pytest.raises(PublicationError) as caught:
        render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    (issue,) = caught.value.issues
    assert issue == (
        "blueprint could not be captured: directory tree cannot be inspected safely: "
        "permission denied while opening the directory root"
    )


def test_a_transient_lean_listing_change_is_retried(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    project = _project(tmp_path)
    open_sources = lean_module.open_project_sources
    calls = []

    def change_once(*args, **kwargs):
        calls.append(kwargs)
        if len(calls) == 1:
            raise TreeChangedError("directory tree changed while it was captured")
        return open_sources(*args, **kwargs)

    monkeypatch.setattr(lean_module, "open_project_sources", change_once)

    assert render_site(project / "blueprint", tmp_path / "out", lean_root=project).unresolved == []
    assert len(calls) == 2
    assert calls[-1]["limits"].max_entries is None  # the Lean walk has no entry cap


def test_a_blueprint_that_changes_while_it_is_read_asks_for_a_retry(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project = _project(tmp_path)

    def changing(*args, **kwargs):
        raise TreeChangedError("directory tree changed while it was captured")

    monkeypatch.setattr(capture_module, "bind_directory_tree", changing)

    with pytest.raises(PublicationError, match="blueprint changed while it was read; retry"):
        render_site(project / "blueprint", tmp_path / "out", lean_root=project)
    assert not (tmp_path / "out").exists()


def test_entries_added_removed_or_renamed_during_a_render_publish_the_captured_generation(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project, output, previous = _published(tmp_path)
    blueprint = project / "blueprint"
    _edit(blueprint / "roadmap/top.md", "The main result.", "Revised.")
    undisturbed = tmp_path / "undisturbed"
    render_site(blueprint, undisturbed, lean_root=project)
    render_pages = render_module._write_data

    def churn_then_render(*args, **kwargs):
        _edit(blueprint / "README.md", "# Overview", "# Edited mid-render")
        (blueprint / "roadmap/added.md").write_text("# Added\n\nSaved mid-render.\n", encoding="utf-8")
        (blueprint / "roadmap/base.md").unlink()
        (blueprint / "roadmap").rename(blueprint / "moved")
        return render_pages(*args, **kwargs)

    monkeypatch.setattr(render_module, "_write_data", churn_then_render)
    render_site(blueprint, output, lean_root=project)

    # Render replaced the previous site with the generation it captured, byte for byte: the revised article,
    # the overview as it was, no added page, Base still published, and nothing under the new directory name.
    assert _tree(output) == _tree(undisturbed) != previous


@pytest.mark.parametrize("schema", ["autoform-publication/v1", "autoform-publication/v2"])
def test_an_older_site_in_the_lean_root_is_never_indexed(tmp_path: Path, schema: str) -> None:
    project = _project(tmp_path)
    (project / "blueprint/proofs.lean").write_text("theorem BlueprintProof : True := trivial\n", encoding="utf-8")
    _edit(project / "blueprint/roadmap/top.md", "lean: Project.top", "lean: BlueprintProof")
    # A site render once wrote, with its copy of the vault's Lean file.
    older = project / "aaa-output"
    older.mkdir()
    (older / "proofs.lean").write_text("theorem BlueprintProof : True := trivial\n", encoding="utf-8")
    _manifest(older, json.dumps({"complete": True, "files": {}, "schema": schema}))

    report = render_site(project / "blueprint", project / "zzz-output", lean_root=project)

    # Read once, from the vault: the site's copy would make the name ambiguous.
    assert report.unresolved == []


def test_audit_and_render_skip_a_site_and_its_mkdocs_copy_alike(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project = _project(tmp_path)
    proofs = project / "blueprint/Proofs.lean"
    proofs.write_text("theorem BlueprintProof : True := trivial\n", encoding="utf-8")
    render_site(project / "blueprint", project / "site-src", lean_root=project)
    # What `mkdocs build` does with the template's docs_dir and site_dir.
    shutil.copytree(project / "site-src", project / "site")
    proofs.write_text("theorem RenamedProof : True := trivial\n", encoding="utf-8")
    render_site(project / "blueprint", project / "site-src", lean_root=project)
    rendered = json.loads((project / "site-src" / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))
    audited: list[str] = []

    def snapshot_project_sources(root, **options):
        snapshot = lean_module.snapshot_project_sources(root, **options)
        audited.append(snapshot.revision)
        return snapshot

    monkeypatch.setattr(audit_module, "snapshot_project_sources", snapshot_project_sources)
    _edit(project / "blueprint/roadmap/top.md", "lean: Project.top", "lean: BlueprintProof")
    result = audit_blueprint(project / "blueprint", lean_root=project)

    assert audited == [rendered["lean_source_revision"]]
    assert ("lean-target-not-found", "Lean declaration target was not found: BlueprintProof") in {
        (finding.code, finding.reason) for finding in result.findings
    }


def test_a_capture_while_render_rewrites_its_manifest_skips_the_stage(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project = _project(tmp_path)
    (project / "blueprint/Proofs.lean").write_text("theorem BlueprintProof : True := trivial\n", encoding="utf-8")
    write_bytes, replace = Path.write_bytes, os.replace
    captured: list[list[str]] = []

    def capture() -> None:
        snapshot = lean_module.snapshot_project_sources(project)
        captured.append(sorted(path.as_posix() for path, _data in snapshot.source_files))

    def truncate_capture_then_write(self: Path, data: bytes) -> int:
        if self.name == PUBLICATION_MANIFEST:
            open(self, "wb").close()  # where an in-place write leaves the file first
            capture()
        return write_bytes(self, data)

    def capture_around_replace(source, target, *args, **kwargs) -> None:
        manifest = Path(target).name == PUBLICATION_MANIFEST
        if manifest:
            capture()
        replace(source, target, *args, **kwargs)
        if manifest:
            capture()

    monkeypatch.setattr(Path, "write_bytes", truncate_capture_then_write)
    monkeypatch.setattr(render_module.os, "replace", capture_around_replace)
    render_site(project / "blueprint", project / "site-src", lean_root=project)

    assert captured
    assert all(files == ["Project/Basic.lean", "blueprint/Proofs.lean"] for files in captured), captured


def test_a_heading_shown_as_code_is_not_a_page_title() -> None:
    text = "```markdown\n# Not the title\n```\n\n# Title\n\nBody.\n"

    assert _first_h1(text) == "Title"


def test_a_fence_that_never_closes_does_not_hide_the_page_title() -> None:
    # The site and article_parts read a fence without a closing line as text.
    text = "Intro.\n\n```lean\n\n# Title\n\nBody.\n"

    assert _first_h1(text) == "Title"
