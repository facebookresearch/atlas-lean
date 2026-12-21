from __future__ import annotations

import errno
import json
import os
from collections.abc import Callable
from pathlib import Path

import pytest

import autoform_cli.audit as audit_module
from autoform_cli.audit import AuditWarning, DeclarationLimit, audit_blueprint, audit_graph
from autoform_cli.elaboration_limits import limits_by_line, limits_in_force
from autoform_cli.graph import Graph, Node, load_graph
from autoform_cli.lean import LeanSourceError, index_project
from tests.blueprint_fixture import _ensure_chapter
from tests.facts_fixture import write_annotated
from tests.unexaminable import unexaminable


def _article(
    blueprint: Path,
    relative: str,
    prose: str = "A precise mathematical statement.",
    *,
    depends: bool = True,
    sources: tuple[str, ...] = (),
    annotated: bool = True,
    **metadata: str,
) -> Path:
    """Write an article, its facts in its annotation, or in its frontmatter where *annotated* is false."""
    _ensure_chapter(blueprint, relative)
    path = blueprint / "roadmap" / relative
    path.parent.mkdir(parents=True, exist_ok=True)
    title = path.stem.replace("-", " ").title()
    properties = [*(f"{key}: {value}" for key, value in metadata.items())]
    lines = ["---", *properties, "---", "", f"# {title}", "", prose]
    if sources:
        lines.extend(["", "## Sources", "", *(f"- [source]({target})" for target in sources)])
    if depends:
        lines.extend(["", "## Depends on", "", "This article has no prerequisites."])
    if annotated:
        write_annotated(path, "\n".join(lines) + "\n")
    else:
        path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return path


def _coverage(
    blueprint: Path,
    text: str = (
        "| Area | Coverage | Evidence |\n"
        "| --- | --- | --- |\n"
        "| Narrative | OUT | No formalization target |"
    ),
) -> Path:
    path = blueprint / "coverage" / "README.md"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(f"# Coverage\n\n{text}\n", encoding="utf-8")
    return path


def _lean_project(tmp_path: Path, spans: dict[str, int]) -> Path:
    """Write one Lean file per declaration, padded to the requested line count."""
    root = tmp_path / "lean"
    root.mkdir(exist_ok=True)
    for name, lines in spans.items():
        steps = "\n".join(f"  -- step {step}" for step in range(lines - 2))
        source = f"theorem {name} : True := by\n{steps}\n  trivial\n"
        (root / f"{name.rsplit('.', 1)[-1]}.lean").write_text(source, encoding="utf-8")
    return root


#: Five 6-line declarations and one of 420 lines, the outlier audit warns about.
_OUTLIER_SPANS = {**{f"Project.small{index}": 6 for index in range(5)}, "Project.big": 420}
_TOO_LARGE = (
    "node-too-large",
    "node's Lean declarations span 420 lines against this project's 6-line median; "
    "split it into pull-request-sized nodes",
)


def _proved_articles(blueprint: Path, spans: dict[str, int], **lean: str) -> None:
    """A roadmap page and a proved article per declaration in *spans*, its file named after the name's last part.

    An article's ``lean:`` is its declaration's name, or *lean* under that last part.
    """
    _coverage(blueprint)
    _article(blueprint, "README.md", depends=False)
    for name in spans:
        stem = name.rsplit(".", 1)[-1]
        _article(
            blueprint, f"{stem}.md", declaration="theorem", statement="formalized", proof="formalized",
            lean=lean.get(stem, name),
        )


def _finding_map(blueprint: Path, *, lean_root: Path | None = None) -> dict[str, list[tuple[str, str]]]:
    result = audit_blueprint(blueprint, lean_root=lean_root)
    findings: dict[str, list[tuple[str, str]]] = {}
    for finding in result.findings:
        findings.setdefault(finding.article_path, []).append((finding.code, finding.reason))
    return findings


def _warning_map(blueprint: Path, *, lean_root: Path | None = None) -> dict[str, list[tuple[str, str]]]:
    result = audit_blueprint(blueprint, lean_root=lean_root)
    warnings: dict[str, list[tuple[str, str]]] = {}
    for warning in result.warnings:
        warnings.setdefault(warning.article_path, []).append((warning.code, warning.message))
    return warnings


def test_clean_audit_has_stable_machine_readable_representation(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    _article(
        blueprint,
        "result.md",
        declaration="theorem",
        statement="formalized",
        proof="formalized",
        lean="Project.result",
    )
    lean_root = tmp_path / "lean"
    lean_root.mkdir()
    (lean_root / "Result.lean").write_text("theorem Project.result : True := trivial\n", encoding="utf-8")

    first = audit_blueprint(blueprint, lean_root=lean_root)
    second = audit_blueprint(blueprint, lean_root=lean_root)

    assert first.clean
    assert first.findings == ()
    assert first.coverage is not None
    assert first.coverage.counts == {
        "MAPPED": 0,
        "DECOMPOSED": 0,
        "INVENTORIED": 0,
        "DEFERRED": 0,
        "OUT": 1,
    }
    assert first.as_dict()["findings"] == []
    assert second.to_json() == first.to_json()
    assert str(tmp_path) not in first.to_json()


def test_audit_rejects_implementation_notes_only_after_proof(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    article_id = "af_0123456789abcdef01234567"
    unproved = {"declaration": "theorem", "statement": "formalized", "lean": "Project.result"}
    _article(blueprint, "result.md", article_id=article_id, **unproved)
    notes = blueprint / ".implementation-notes"
    notes.mkdir()
    note = notes / f"{article_id}.md"
    note.write_text("route\n", encoding="utf-8")
    assert audit_blueprint(blueprint).clean

    _article(blueprint, "result.md", article_id=article_id, proof="formalized", **unproved)
    findings = _finding_map(blueprint)["roadmap/result.md"]
    assert findings == [
        (
            "stale-implementation-note",
            f"completed implementation scope still has .implementation-notes/{article_id}.md; delete it",
        )
    ]

    note.unlink()
    assert audit_blueprint(blueprint).clean


def test_audit_finds_a_stale_note_under_the_node_id_or_the_article_id(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    article_id = "af_0123456789abcdef01234567"
    proved = {"declaration": "theorem", "statement": "formalized", "proof": "formalized", "lean": "Project.result"}
    _article(blueprint, "chapter/result.md", article_id=article_id, **proved)
    notes = blueprint / ".implementation-notes"
    (notes / "chapter").mkdir(parents=True)
    for name in ("chapter/result.md", f"{article_id}.md"):
        (notes / name).write_text("route\n", encoding="utf-8")

    reason = "completed implementation scope still has .implementation-notes/{}; delete it"
    assert _finding_map(blueprint)["roadmap/chapter/result.md"] == [
        ("stale-implementation-note", reason.format(name)) for name in (f"{article_id}.md", "chapter/result.md")
    ]


@pytest.mark.parametrize(
    ("linked", "note"),
    [(".implementation-notes", "af_0123456789abcdef01234567.md"), (".implementation-notes/chapter", "result.md")],
    ids=["notes-folder", "folder-of-notes"],
)
def test_audit_never_asks_to_delete_a_note_behind_a_linked_folder(tmp_path: Path, linked: str, note: str) -> None:
    """Deleting it would delete a file outside the vault; the loader warns about the link instead."""
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    proved = {"declaration": "theorem", "statement": "formalized", "proof": "formalized", "lean": "Project.result"}
    _article(blueprint, "chapter/result.md", article_id="af_0123456789abcdef01234567", **proved)
    outside = tmp_path / "outside"
    outside.mkdir()
    (outside / note).write_text("route\n", encoding="utf-8")
    (blueprint / linked).parent.mkdir(parents=True, exist_ok=True)
    try:
        (blueprint / linked).symlink_to(outside, target_is_directory=True)
    except OSError:
        pytest.skip("symlinks are unavailable")

    result = audit_blueprint(blueprint)

    assert result.clean
    assert [(warning.article_path, warning.code) for warning in result.warnings] == [
        (linked, "invalid-implementation-note")
    ]


@pytest.mark.parametrize(
    ("child", "stale"),
    [
        pytest.param({}, False, id="no-formalizable-child"),
        pytest.param(
            {"declaration": "theorem", "statement": "formalized", "lean": "Project.result"}, False, id="unproved-child"
        ),
        pytest.param(
            {"declaration": "theorem", "statement": "formalized", "proof": "formalized", "lean": "Project.result"},
            True,
            id="proved-child",
        ),
    ],
)
def test_container_note_is_stale_when_its_formalizable_subtree_is_proved(
    tmp_path: Path, child: dict[str, str], stale: bool
) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    container_id = "af_0123456789abcdef01234567"
    _article(blueprint, "chapter/README.md", article_id=container_id)
    _article(blueprint, "chapter/result.md", article_id="af_89abcdef0123456701234567", **child)
    notes = blueprint / ".implementation-notes"
    notes.mkdir()
    (notes / f"{container_id}.md").write_text("chapter route\n", encoding="utf-8")

    codes = {finding.code for finding in audit_blueprint(blueprint).findings}

    assert ("stale-implementation-note" in codes) is stale


@pytest.mark.parametrize(
    ("unproved", "proved"),
    [
        ("a.md", "b.md"),
        ("b.md", "a.md"),
        ("a.md", "section/done.md"),
        ("z.md", "section/done.md"),
        ("section/open.md", "done.md"),
    ],
)
def test_container_note_stays_while_any_article_in_its_scope_is_unproved(
    tmp_path: Path, unproved: str, proved: str
) -> None:
    # Two sibling leaves in either order, an open leaf on either side of a proved section, and an open nested leaf.
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    container_id = "af_0123456789abcdef01234567"
    _article(blueprint, "chapter/README.md", article_id=container_id)
    if "section/" in unproved + proved:
        _article(blueprint, "chapter/section/README.md", article_id="af_200000000000000000000000")
    theorem = {"declaration": "theorem", "statement": "formalized"}
    _article(blueprint, f"chapter/{unproved}", article_id="af_100000000000000000000000", lean="Project.open", **theorem)
    _article(
        blueprint,
        f"chapter/{proved}",
        article_id="af_300000000000000000000000",
        lean="Project.done",
        proof="formalized",
        **theorem,
    )
    notes = blueprint / ".implementation-notes"
    notes.mkdir()
    (notes / f"{container_id}.md").write_text("chapter route\n", encoding="utf-8")

    assert audit_blueprint(blueprint).clean


@pytest.mark.parametrize("layout", ["deferred-leaf", "deferred-container", "proved-deferred-leaf"])
def test_a_container_note_counts_a_leaf_marked_not_ready_as_the_site_does(tmp_path: Path, layout: str) -> None:
    # The site keeps a scope open for a leaf marked not_ready until it is proved, but not for a container.
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    container_id = "af_0123456789abcdef01234567"
    _article(blueprint, "chapter/README.md", article_id=container_id)
    proved = {"declaration": "theorem", "statement": "formalized", "proof": "formalized"}
    if layout != "proved-deferred-leaf":
        _article(
            blueprint, "chapter/done.md", article_id="af_100000000000000000000000", lean="Project.done", **proved
        )
    if layout == "deferred-leaf":
        _article(blueprint, "chapter/later.md", article_id="af_200000000000000000000000", not_ready="true")
    elif layout == "deferred-container":
        _article(
            blueprint, "chapter/section/README.md", article_id="af_300000000000000000000000", not_ready="true"
        )
        _article(
            blueprint,
            "chapter/section/also.md",
            article_id="af_400000000000000000000000",
            lean="Project.also",
            **proved,
        )
    else:  # the chapter's only target: a proved leaf still marked not_ready
        _article(
            blueprint,
            "chapter/later.md",
            article_id="af_200000000000000000000000",
            lean="Project.later",
            not_ready="true",
            **proved,
        )
    notes = blueprint / ".implementation-notes"
    notes.mkdir()
    (notes / f"{container_id}.md").write_text("chapter route\n", encoding="utf-8")

    findings = {(finding.article_path, finding.code) for finding in audit_blueprint(blueprint).findings}

    stale = {("roadmap/chapter/README.md", "stale-implementation-note")}
    assert findings == (set() if layout == "deferred-leaf" else stale)


@pytest.mark.parametrize("proved", [False, True])
def test_a_container_note_never_counts_a_catalog_marked_not_ready(tmp_path: Path, proved: bool) -> None:
    # The site counts no catalog as a target, so a catalog neither holds a note nor makes it stale.
    blueprint = tmp_path / "blueprint"
    _coverage(
        blueprint,
        "| Area | Coverage | Evidence |\n| --- | --- | --- |\n"
        "| Inventory | INVENTORIED | [Chapter](../roadmap/chapter/README.md) |",
    )
    (blueprint / "sources").mkdir()
    (blueprint / "sources/ledger.md").write_text("# Ledger\n", encoding="utf-8")
    container_id = "af_0123456789abcdef01234567"
    _article(blueprint, "chapter/README.md", article_id=container_id)
    checked = {"statement": "formalized", "proof": "formalized"}
    _article(
        blueprint,
        "chapter/inventory.md",
        sources=("../../sources/ledger.md",),
        catalog="module",
        not_ready="true",
        **({"lean": "Project.inventory", **checked} if proved else {}),
    )
    if not proved:
        _article(blueprint, "chapter/done.md", declaration="theorem", lean="Project.done", **checked)
    notes = blueprint / ".implementation-notes"
    notes.mkdir()
    (notes / f"{container_id}.md").write_text("chapter route\n", encoding="utf-8")

    findings = {(finding.article_path, finding.code) for finding in audit_blueprint(blueprint).findings}

    assert findings == (set() if proved else {("roadmap/chapter/README.md", "stale-implementation-note")})


def test_container_note_audit_handles_deep_containment_iteratively(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    blueprint = tmp_path / "blueprint"
    notes = blueprint / ".implementation-notes"
    notes.mkdir(parents=True)
    article_id = "af_0123456789abcdef01234567"
    (notes / f"{article_id}.md").write_text("deep route\n", encoding="utf-8")
    nodes: dict[str, Node] = {}
    for index in range(1_200):
        node_id = f"n{index}"
        nodes[node_id] = Node(
            id=node_id,
            title=node_id,
            path=blueprint / "roadmap" / f"{node_id}.md",
            dependencies=(),
            parent=f"n{index - 1}" if index else None,
            depth=index,
            article_id=article_id if index == 0 else None,
            declaration="theorem" if index == 1_199 else None,
            statement_formalized=index == 1_199,
            proof_formalized=index == 1_199,
            lean="Project.result" if index == 1_199 else None,
        )
    graph = Graph(blueprint_dir=blueprint, nodes=nodes)
    monkeypatch.setattr(
        audit_module,
        "_read_article",
        lambda _path: audit_module._ArticleShape("A precise mathematical statement.", True),
    )

    result = audit_graph(graph, coverage_findings=[])

    assert any(finding.code == "stale-implementation-note" for finding in result.findings)


@pytest.mark.parametrize(
    "filename",
    [
        "af_111111111111111111111111.md",
        "bad name.md",
        pytest.param(
            "bad:name.md",
            marks=pytest.mark.skipif(os.name == "nt", reason="colon is not a Windows filename"),
        ),
    ],
)
def test_audit_reports_invalid_note_at_its_blueprint_path(
    tmp_path: Path, filename: str
) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    _article(blueprint, "result.md")
    notes = blueprint / ".implementation-notes"
    notes.mkdir()
    (notes / filename).write_text("orphan\n", encoding="utf-8")

    result = audit_blueprint(blueprint)

    assert result.clean
    assert [(warning.article_path, warning.code) for warning in result.warnings] == [
        (f".implementation-notes/{filename}", "invalid-implementation-note")
    ]


def test_audit_reports_a_notes_path_that_is_a_file_at_that_path(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    _article(blueprint, "result.md")
    (blueprint / ".implementation-notes").write_text("route\n", encoding="utf-8")

    result = audit_blueprint(blueprint)

    assert result.clean
    assert [(warning.article_path, warning.code) for warning in result.warnings] == [
        (".implementation-notes", "invalid-implementation-note")
    ]


@pytest.mark.skipif(not hasattr(os, "geteuid") or os.geteuid() == 0, reason="permissions do not bind root")
@pytest.mark.parametrize(
    ("locked", "mode", "path"),
    [
        (".implementation-notes", 0, ".implementation-notes"),
        (".implementation-notes", 0o644, ".implementation-notes/af_111111111111111111111111.md"),
        ("", 0o311, "."),
    ],
    ids=["unlistable-notes-folder", "unsearchable-notes-folder", "unlistable-blueprint"],
)
def test_audit_reports_notes_that_cannot_be_read(tmp_path: Path, locked: str, mode: int, path: str) -> None:
    """A proved article sends audit looking for its stale note, which it must not crash on."""
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    _article(
        blueprint,
        "result.md",
        article_id="af_0123456789abcdef01234567",
        declaration="theorem",
        statement="formalized",
        proof="formalized",
        lean="Project.result",
    )
    (blueprint / ".implementation-notes").mkdir()
    (blueprint / ".implementation-notes" / "af_111111111111111111111111.md").write_text("route\n", encoding="utf-8")
    directory = blueprint / locked
    directory.chmod(mode)
    try:
        result = audit_blueprint(blueprint)
    finally:
        directory.chmod(0o755)

    assert result.clean
    assert [(warning.article_path, warning.code) for warning in result.warnings] == [
        (path, "invalid-implementation-note")
    ]


def test_coverage_may_not_link_into_an_unpublished_folder(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _article(blueprint, "drafts/README.md", published="false")
    _article(blueprint, "drafts/idea.md", declaration="theorem")
    _coverage(
        blueprint, "| Area | Coverage | Evidence |\n| --- | --- | --- |\n| Ideas | DECOMPOSED | [Idea](../roadmap/drafts/idea.md) |"
    )

    assert ("unpublished-coverage-target", "coverage link names an unpublished folder, which render omits: "
            "'../roadmap/drafts/idea.md' (line 5)") in {
        (finding.code, finding.reason) for finding in audit_blueprint(blueprint).findings
    }


@pytest.mark.parametrize(
    ("page", "text", "code"),
    [
        ("roadmap/result.md", "## Sources\n\n- [the\n  paper](../sources/missing.md)\n", "source-not-found"),
        ("coverage/README.md", "See [the\npaper](../sources/missing.md).\n", "coverage-not-found"),
    ],
)
def test_a_broken_link_whose_text_wraps_is_a_warning(tmp_path: Path, page: str, text: str, code: str) -> None:
    # Audit never read these links, so a finding would fail a blueprint that passed (#325).
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    _article(blueprint, "result.md", declaration="theorem")
    path = blueprint / page
    path.write_text(f"{path.read_text(encoding='utf-8')}\n{text}", encoding="utf-8")

    assert page not in _finding_map(blueprint)
    assert [found for found, _ in _warning_map(blueprint)[page]] == [code]


@pytest.mark.parametrize("folder", ["roadmap", "roadmap/chapter"])
def test_audit_reports_a_misplaced_notes_directory_where_it_is(tmp_path: Path, folder: str) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    article_id = "af_0123456789abcdef01234567"
    _article(blueprint, "result.md", article_id=article_id, declaration="theorem")
    misplaced = blueprint / folder / ".implementation-notes"
    misplaced.mkdir(parents=True)
    (misplaced / f"{article_id}.md").write_text("Mathlib gap.\n", encoding="utf-8")

    result = audit_blueprint(blueprint)

    # Hidden entries are no part of the roadmap, as for render, so the directory itself is named.
    assert result.clean
    assert [(warning.article_path, warning.code) for warning in result.warnings] == [
        (f"{folder}/.implementation-notes", "invalid-implementation-note")
    ]


def test_audit_reports_formalizable_structure(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    _article(
        blueprint,
        "chapter/README.md",
        prose="",
        depends=False,
        declaration="theorem",
    )
    _article(blueprint, "chapter/child.md", declaration="lemma")

    findings = _finding_map(blueprint)["roadmap/chapter/README.md"]
    codes = {code for code, _reason in findings}

    assert codes == {
        "formalizable-container",
        "missing-depends-section",
        "missing-statement-text",
    }
    assert all(reason for _code, reason in findings)


def test_audit_requires_mathlib_declaration_and_declaration_intent_on_evidenced_leaf(
    tmp_path: Path,
) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    _article(blueprint, "upstream.md", mathlib="true")
    _article(blueprint, "local.md", statement="formalized", lean="Project.local")
    _article(blueprint, "exposition.md")

    findings = _finding_map(blueprint)

    upstream_codes = {code for code, _reason in findings["roadmap/upstream.md"]}
    local_codes = {code for code, _reason in findings["roadmap/local.md"]}
    assert upstream_codes == {"mathlib-without-declaration", "missing-declaration-intent"}
    assert local_codes == {"missing-declaration-intent"}
    assert "roadmap/exposition.md" not in findings


def test_audit_accepts_an_explicit_non_dispatchable_module_catalog(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(
        blueprint,
        "| Area | Coverage | Evidence |\n"
        "| --- | --- | --- |\n"
        "| Existing module | INVENTORIED | "
        "[Catalog](../roadmap/existing-module.md) |",
    )
    ledger = blueprint / "sources" / "existing-module.md"
    ledger.parent.mkdir(parents=True)
    ledger.write_text("# Existing module declarations\n", encoding="utf-8")
    _article(
        blueprint,
        "existing-module.md",
        catalog="module",
        lean="Existing.alpha",
        statement="formalized",
        proof="formalized",
        sources=("../sources/existing-module.md",),
    )
    lean_root = tmp_path / "lean"
    lean_root.mkdir()
    (lean_root / "Existing.lean").write_text(
        "namespace Existing\ntheorem alpha : True := by trivial\nend Existing\n",
        encoding="utf-8",
    )

    result = audit_blueprint(blueprint, lean_root=lean_root)

    assert result.clean
    payload = json.loads(result.to_json())
    assert payload["coverage"]["schema"] == "autoform-coverage/v2"
    assert payload["coverage"]["counts"]["INVENTORIED"] == 1
    assert payload["coverage"]["entries"][0]["disposition"] == "INVENTORIED"


def test_audit_requires_module_catalog_lean_targets_to_resolve(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(
        blueprint,
        "| Area | Coverage | Evidence |\n"
        "| --- | --- | --- |\n"
        "| Existing module | INVENTORIED | "
        "[Catalog](../roadmap/existing-module.md) |",
    )
    ledger = blueprint / "sources" / "existing-module.md"
    ledger.parent.mkdir(parents=True)
    ledger.write_text("# Existing module declarations\n", encoding="utf-8")
    _article(
        blueprint,
        "existing-module.md",
        catalog="module",
        lean="Missing.noSuchDeclaration",
        statement="formalized",
        proof="formalized",
        sources=("../sources/existing-module.md",),
    )
    lean_root = tmp_path / "lean"
    lean_root.mkdir()
    (lean_root / "Other.lean").write_text(
        "theorem Existing.other : True := by trivial\n",
        encoding="utf-8",
    )

    findings = _finding_map(blueprint, lean_root=lean_root)

    assert findings["roadmap/existing-module.md"] == [
        (
            "lean-target-not-found",
            "Lean declaration target was not found: Missing.noSuchDeclaration; "
            "a name Lean generates is not indexed and belongs in the catalog's ledger",
        )
    ]


def test_audit_reports_a_catalog_that_links_no_ledger_under_sources(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    _article(blueprint, "existing-module.md", catalog="module", sources=("https://example.com/ledger.md",))

    assert _finding_map(blueprint)["roadmap/existing-module.md"] == [
        (
            "catalog-missing-ledger",
            "module catalog links no declaration ledger under blueprint/sources/ from '## Sources'",
        )
    ]


def test_audit_reports_a_catalog_container_once(tmp_path: Path) -> None:
    """A catalog that contains articles is reported as such, and only as such.

    The walk that checks a row's role stops at leaves, so a catalog container
    was also called unclassified inventory although the row reached it, here
    once directly and once through a containing chapter.
    """
    blueprint = tmp_path / "blueprint"
    _coverage(
        blueprint,
        "| Area | Coverage | Evidence |\n"
        "| --- | --- | --- |\n"
        "| Existing modules | INVENTORIED | [Modules](../roadmap/modules/README.md) |\n"
        "| Library | INVENTORIED | [Library](../roadmap/library/README.md) |",
    )
    ledger = blueprint / "sources" / "ledger.md"
    ledger.parent.mkdir(parents=True)
    ledger.write_text("# Module declarations\n", encoding="utf-8")
    _article(blueprint, "modules/README.md", catalog="module", sources=("../../sources/ledger.md",))
    _article(blueprint, "modules/basic.md", catalog="module", sources=("../../sources/ledger.md",))
    _article(blueprint, "library/README.md", depends=False)
    _article(blueprint, "library/extra/README.md", catalog="module", sources=("../../../sources/ledger.md",))
    _article(blueprint, "library/extra/more.md", catalog="module", sources=("../../../sources/ledger.md",))

    findings = _finding_map(blueprint)

    reason = "catalog article has contained articles; a module catalog must be a leaf"
    assert findings == {
        "roadmap/library/extra/README.md": [("catalog-container", reason)],
        "roadmap/modules/README.md": [("catalog-container", reason)],
    }


def test_audit_validates_local_source_links_without_network_access(tmp_path: Path, monkeypatch) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    source = blueprint / "sources" / "paper.md"
    source.parent.mkdir(parents=True)
    source.write_text("# Paper\n\n## Theorem\n", encoding="utf-8")
    # attr_list is enabled in the generated config, so `{#id}` is the anchor, not the heading's slug.
    (blueprint / "sources" / "attr.md").write_text(
        "---\n---\n\n# Paper\n\n## A result {#main-result .highlight data-kind=result}\n\nText.\n", encoding="utf-8"
    )
    (blueprint / ".drafts").mkdir()
    (blueprint / ".drafts" / "notes.md").write_text("# Notes\n", encoding="utf-8")
    (blueprint / "sources" / ".private").mkdir()
    (blueprint / "sources" / ".private" / "paper.md").write_text("# Paper\n", encoding="utf-8")
    _article(
        blueprint,
        "chapter/result.md",
        declaration="theorem",
        origin="cited",
        sources=(
            "../../sources/paper.md#theorem",
            "../../sources/attr.md#main-result",
            "../../sources/missing.md",
            "../../../outside.md",
            "../../.drafts/notes.md",
            # Check only warns about this one; audit, the stricter gate, still reports it.
            "../../sources/.private/paper.md",
            "https://example.invalid/paper",
            "ftp://example.invalid/paper",
            "//example.invalid/paper",
            "%00",
            "http://[oops/paper",
        ),
    )

    def fail_network(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("audit attempted network access")

    monkeypatch.setattr("socket.create_connection", fail_network)
    findings = _finding_map(blueprint)["roadmap/chapter/result.md"]

    assert findings == [
        ("hidden-source-target", "source link names a hidden path, which render omits: '../../.drafts/notes.md'"),
        (
            "hidden-source-target",
            "source link names a hidden path, which render omits: '../../sources/.private/paper.md'",
        ),
        ("malformed-source-link", "source link contains an invalid path: '%00'"),
        ("malformed-source-url", "source link is not a valid URL: 'http://[oops/paper'"),
        ("source-escapes-blueprint", "source link escapes the blueprint: '../../../outside.md'"),
        ("source-not-found", "source link does not resolve to a file: '../../sources/missing.md'"),
        ("unsupported-source-link", "source link uses a network location: '//example.invalid/paper'"),
        ("unsupported-source-link", "source link uses unsupported scheme: 'ftp://example.invalid/paper'"),
    ]


def test_audit_reports_a_source_link_through_a_symlink_loop_alike_on_every_python(tmp_path: Path) -> None:
    # The kernel stops at the loop, wherever the rest of the path would lead.
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    (blueprint / "sources").mkdir()
    (tmp_path / "away").mkdir()
    (tmp_path / "away" / "note.txt").write_text("outside\n", encoding="utf-8")
    try:
        (blueprint / "sources" / "loop.md").symlink_to("loop.md")
        (tmp_path / "outer.md").symlink_to("outer.md")
        # A loop behind a symbolic link that leaves the blueprint, and one before it.
        (blueprint / "sources" / "away").symlink_to(tmp_path / "away")
        (tmp_path / "away" / "loop.md").symlink_to("loop.md")
    except OSError:
        pytest.skip("symlinks are unavailable")
    sources = ("../sources/loop.md", "../../outer.md", "../sources/away/loop.md", "../sources/loop.md/../away/note.txt")
    _article(blueprint, "result.md", declaration="theorem", origin="cited", sources=sources)

    assert _finding_map(blueprint)["roadmap/result.md"] == [
        ("source-escapes-blueprint", "source link escapes the blueprint: '../../outer.md'"),
        ("source-not-found", "source link does not resolve to a file: '../sources/away/loop.md'"),
        ("source-not-found", "source link does not resolve to a file: '../sources/loop.md'"),
        ("source-not-found", "source link does not resolve to a file: '../sources/loop.md/../away/note.txt'"),
    ]


def test_audit_of_a_blueprint_behind_a_link_that_cannot_be_read_matches_the_blueprint_itself(
    tmp_path: Path, unreadable_link: Callable[[Path, Path | str], None]
) -> None:
    # A link above the blueprint that cannot be read changes nothing inside it.
    real = tmp_path / "real" / "blueprint"
    _coverage(real, "| Area | Coverage | Evidence |\n| --- | --- | --- |\n| Result | DECOMPOSED | [R](../roadmap/result.md) |")
    _article(real, "result.md", declaration="theorem")
    unreadable_link(tmp_path / "via", tmp_path / "real")

    findings = audit_blueprint(tmp_path / "via" / "blueprint").findings

    assert findings == audit_blueprint(real).findings
    assert "invalid-graph" not in {finding.code for finding in findings}


@pytest.mark.skipif(not hasattr(os, "geteuid") or os.geteuid() == 0, reason="permissions do not bind root")
def test_audit_reports_a_source_link_under_an_unreadable_directory_as_missing(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    sources = ("../sources/locked/paper.txt",)
    _article(blueprint, "result.md", declaration="theorem", origin="cited", sources=sources)
    locked = blueprint / "sources" / "locked"
    locked.mkdir(parents=True)
    locked.chmod(0)
    try:
        findings = _finding_map(blueprint)["roadmap/result.md"]
    finally:
        locked.chmod(0o755)

    assert findings == [("source-not-found", "source link does not resolve to a file: '../sources/locked/paper.txt'")]


def test_audit_rejects_missing_markdown_source_anchor(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    source = blueprint / "sources" / "paper.md"
    source.parent.mkdir(parents=True)
    source.write_text("# Paper\n\n## Actual theorem\n", encoding="utf-8")
    _article(
        blueprint,
        "result.md",
        declaration="theorem",
        origin="cited",
        sources=("../sources/paper.md#missing-theorem",),
    )

    findings = _finding_map(blueprint)["roadmap/result.md"]
    assert findings == [
        (
            "source-anchor-not-found",
            "source link fragment does not resolve: '../sources/paper.md#missing-theorem'",
        )
    ]


def test_audit_validates_lean_targets_only_when_root_is_supplied(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    _article(
        blueprint,
        "missing.md",
        declaration="theorem",
        statement="formalized",
        lean="Project.missing",
    )
    _article(
        blueprint,
        "wrong-kind.md",
        declaration="theorem",
        statement="formalized",
        lean="Project.value",
    )
    lean_root = tmp_path / "lean"
    lean_root.mkdir()
    (lean_root / "Value.lean").write_text("def Project.value : Nat := 1\n", encoding="utf-8")

    without_lean = _finding_map(blueprint)
    with_lean = _finding_map(blueprint, lean_root=lean_root)

    assert "roadmap/missing.md" not in without_lean
    assert with_lean["roadmap/missing.md"] == [
        ("lean-target-not-found", "Lean declaration target was not found: Project.missing")
    ]
    assert with_lean["roadmap/wrong-kind.md"] == [
        ("lean-target-kind-mismatch", "Lean target kind def does not match declaration intent theorem")
    ]


def test_audit_checks_the_lean_target_kind_past_the_declaration_s_modifiers(tmp_path: Path) -> None:
    """Render and progress read `def` in `noncomputable def`; audit looked up the whole value, found no
    command, and skipped the kind check without a word."""
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    _article(blueprint, "wrong-kind.md", declaration="noncomputable def", statement="formalized", lean="Project.fact")
    _article(blueprint, "right-kind.md", declaration="public theorem", statement="formalized", lean="Project.fact")
    lean_root = tmp_path / "lean"
    lean_root.mkdir()
    (lean_root / "Fact.lean").write_text("theorem Project.fact : True := trivial\n", encoding="utf-8")

    findings = _finding_map(blueprint, lean_root=lean_root)

    assert findings["roadmap/wrong-kind.md"] == [
        ("lean-target-kind-mismatch", "Lean target kind theorem does not match declaration intent noncomputable def")
    ]
    assert "roadmap/right-kind.md" not in findings


def test_audit_reports_a_target_defined_more_than_once_and_checks_nothing_else_of_it(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    _article(blueprint, "result.md", declaration="theorem", statement="formalized", lean="Project.result")
    lean_root = tmp_path / "lean"
    lean_root.mkdir()
    (lean_root / "A.lean").write_text("def Project.result : Nat := 1\n", encoding="utf-8")
    (lean_root / "B.lean").write_text("private def Project.result : Nat := 1\n", encoding="utf-8")
    (lean_root / "C.lean").write_text("\ndef Project.result : Nat := 1\n", encoding="utf-8")

    assert _finding_map(blueprint, lean_root=lean_root)["roadmap/result.md"] == [
        (
            "lean-target-ambiguous",
            "Lean declaration target is defined more than once: Project.result (A.lean:1, B.lean:1, C.lean:2)",
        )
    ]


def test_audit_accepts_wanted_targets_as_statements_but_not_proofs(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    mathlib = {"declaration": "theorem", "mathlib": "true"}
    articles = {
        "stated.md": {"declaration": "theorem", "statement": "formalized", "lean": "W.stated"},
        "corollary.md": {"declaration": "corollary", "statement": "formalized", "lean": "W.legacy"},
        "alias.md": {"declaration": "lemma", "statement": "formalized", "lean": "W.ofStated"},
        "draft.md": {"declaration": "theorem", "lean": "W.draft"},
        "axiom.md": {"declaration": "axiom", "statement": "formalized", "lean": "W.postulate"},
        "known.md": {**mathlib, "mathlib_declaration": "Nat.add", "lean": "W.known"},
        "cited.md": {**mathlib, "statement": "formalized", "mathlib_declaration": "Nat.mul", "lean": "W.cited"},
        "proved.md": {"declaration": "theorem", "statement": "formalized", "proof": "formalized", "lean": "W.proved"},
        "signature.md": {"declaration": "def", "lean": "W.signature"},
        "defined.md": {"declaration": "definition", "statement": "formalized", "lean": "W.defined"},
        "instance.md": {"declaration": "instance", "lean": "W.instFoo"},
        "wrong-kind.md": {"declaration": "theorem", "statement": "formalized", "lean": "W.signature"},
        # An intent the table lacks is no theorem's; a capitalized one still is.
        "loose.md": {"declaration": "example", "statement": "formalized", "lean": "W.loose"},
        "capital.md": {"declaration": "Theorem", "statement": "formalized", "lean": "W.capital"},
        "known-def.md": {**mathlib, "declaration": "def", "mathlib_declaration": "Nat.succ", "lean": "W.knownDef"},
        "known-alias.md": {**mathlib, "mathlib_declaration": "Nat.add_comm", "lean": "W.ofKnown"},
    }
    for relative, metadata in articles.items():
        _article(blueprint, relative, **metadata)
    lean_root = tmp_path / "lean"
    lean_root.mkdir()
    source = [
        "namespace W",
        "public theorem_wanted stated : True",
        "alias ofStated := stated",
        "theorem_wanted draft : True",
        "theorem_wanted postulate : True",
        "theorem_wanted known : True",
        "alias ofKnown := known",
        "theorem_wanted cited : True",
        "proof_wanted legacy : True",
        "theorem_wanted proved : True",
        "def_wanted signature : Nat",
        "def_wanted defined : Nat",
        "instance_wanted instFoo : Inhabited Nat",
        "theorem_wanted loose : True",
        "theorem_wanted capital : True",
        "def_wanted knownDef : Nat",
        "end W",
    ]
    (lean_root / "Wanted.lean").write_text("\n".join(source) + "\n", encoding="utf-8")

    def wanted(name: str, keyword: str, claim: str) -> list[tuple[str, str]]:
        return [
            (
                "lean-target-wanted",
                f"lean target {name} is a {keyword}, which defers its proof or construction, so it cannot back {claim}",
            )
        ]

    findings = _finding_map(blueprint, lean_root=lean_root)
    assert findings == {
        "roadmap/proved.md": wanted("W.proved", "theorem_wanted", "proof: formalized"),
        "roadmap/known.md": wanted("W.known", "theorem_wanted", "mathlib: true"),
        "roadmap/cited.md": wanted("W.cited", "theorem_wanted", "mathlib: true"),
        "roadmap/known-def.md": wanted("W.knownDef", "def_wanted", "mathlib: true"),
        "roadmap/known-alias.md": [
            (
                "lean-target-wanted",
                "lean target W.ofKnown is an alias of a theorem_wanted, which defers its proof or construction, "
                "so it cannot back mathlib: true",
            )
        ],
        "roadmap/defined.md": wanted(
            "W.defined", "def_wanted", "statement: formalized, which proves a definition"
        ),
        "roadmap/wrong-kind.md": [
            ("lean-target-kind-mismatch", "Lean target kind def_wanted does not match declaration intent theorem")
        ],
        "roadmap/axiom.md": [
            ("lean-target-kind-mismatch", "Lean target kind theorem_wanted does not match declaration intent axiom")
        ],
    }
    # A statement a wanted target backs passes. Under the strict policy a dependent waits for its proof.
    assert _warning_map(blueprint, lean_root=lean_root) == {}

    # Under the open policy a dependent's proof may cite an open statement, but not a wanted placeholder.
    (blueprint / "roadmap" / "README.md").write_text(
        "---\nopen_statements: allowed\n---\n\n# Roadmap\n", encoding="utf-8"
    )
    # The findings do not depend on the policy: a Mathlib article counts as proved under both.
    assert _finding_map(blueprint, lean_root=lean_root) == findings
    cannot_cite = "which no dependent can cite; state the theorem with a sorry proof instead"
    assert _warning_map(blueprint, lean_root=lean_root) == {
        "roadmap/alias.md": [
            ("lean-target-wanted", f"lean target W.ofStated is an alias of a theorem_wanted, {cannot_cite}")
        ],
        "roadmap/capital.md": [("lean-target-wanted", f"lean target W.capital is a theorem_wanted, {cannot_cite}")],
        "roadmap/corollary.md": [("lean-target-wanted", f"lean target W.legacy is a proof_wanted, {cannot_cite}")],
        "roadmap/stated.md": [("lean-target-wanted", f"lean target W.stated is a theorem_wanted, {cannot_cite}")],
    }


def test_audit_reads_every_wanted_command_behind_each_claim(tmp_path: Path) -> None:
    """Wanted commands past the test above: a proof_wanted behind proof: formalized and mathlib: true, an
    instance_wanted behind a stated instance and mathlib: true, and an alias of a def_wanted behind a stated
    definition. The open policy warns for a proposition and for a theorem written with a modifier."""

    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    mathlib = {"mathlib": "true"}
    articles = {
        "proved.md": {"declaration": "theorem", "statement": "formalized", "proof": "formalized", "lean": "W.legacy"},
        "instance.md": {"declaration": "instance", "statement": "formalized", "lean": "W.instFoo"},
        "alias.md": {"declaration": "def", "statement": "formalized", "lean": "W.ofSignature"},
        "known.md": {**mathlib, "declaration": "theorem", "mathlib_declaration": "Nat.add", "lean": "W.known"},
        "known-inst.md": {**mathlib, "declaration": "instance", "mathlib_declaration": "Nat.mul", "lean": "W.instK"},
        "proposition.md": {"declaration": "proposition", "statement": "formalized", "lean": "W.claim"},
        "private.md": {"declaration": "private theorem", "statement": "formalized", "lean": "W.secret"},
    }
    for relative, metadata in articles.items():
        _article(blueprint, relative, **metadata)
    lean_root = tmp_path / "lean"
    lean_root.mkdir()
    source = [
        "namespace W",
        "proof_wanted legacy : True",
        "instance_wanted instFoo : Inhabited Nat",
        "def_wanted signature : Nat",
        "alias ofSignature := signature",
        "proof_wanted known : True",
        "instance_wanted instK : Inhabited Nat",
        "theorem_wanted claim : True",
        "theorem_wanted secret : True",
        "end W",
    ]
    (lean_root / "Wanted.lean").write_text("\n".join(source) + "\n", encoding="utf-8")

    def wanted(name: str, what: str, claim: str) -> list[tuple[str, str]]:
        reason = f"lean target {name} is {what}, which defers its proof or construction, so it cannot back {claim}"
        return [("lean-target-wanted", reason)]

    defines = "statement: formalized, which proves a definition"
    assert _finding_map(blueprint, lean_root=lean_root) == {
        "roadmap/proved.md": wanted("W.legacy", "a proof_wanted", "proof: formalized"),
        "roadmap/instance.md": wanted("W.instFoo", "a instance_wanted", defines),
        "roadmap/alias.md": wanted("W.ofSignature", "an alias of a def_wanted", defines),
        "roadmap/known.md": wanted("W.known", "a proof_wanted", "mathlib: true"),
        "roadmap/known-inst.md": wanted("W.instK", "a instance_wanted", "mathlib: true"),
    }
    assert _warning_map(blueprint, lean_root=lean_root) == {}

    (blueprint / "roadmap" / "README.md").write_text(
        "---\nopen_statements: allowed\n---\n\n# Roadmap\n", encoding="utf-8"
    )
    cannot_cite = "which no dependent can cite; state the theorem with a sorry proof instead"
    assert _warning_map(blueprint, lean_root=lean_root) == {
        "roadmap/proposition.md": [("lean-target-wanted", f"lean target W.claim is a theorem_wanted, {cannot_cite}")],
        "roadmap/private.md": [("lean-target-wanted", f"lean target W.secret is a theorem_wanted, {cannot_cite}")],
    }


def test_audit_rejects_a_wanted_target_behind_a_proved_catalog(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(
        blueprint,
        "| Area | Coverage | Evidence |\n"
        "| --- | --- | --- |\n"
        "| Existing modules | INVENTORIED | "
        "[Proved](../roadmap/proved.md), [Stated](../roadmap/stated.md) |",
    )
    ledger = blueprint / "sources" / "existing-module.md"
    ledger.parent.mkdir(parents=True)
    ledger.write_text("# Existing module declarations\n", encoding="utf-8")
    for relative, proof in (("proved.md", {"proof": "formalized"}), ("stated.md", {})):
        _article(
            blueprint,
            relative,
            catalog="module",
            lean="W.sturm W.ofSturm",
            statement="formalized",
            sources=("../sources/existing-module.md",),
            **proof,
        )
    lean_root = tmp_path / "lean"
    lean_root.mkdir()
    (lean_root / "Wanted.lean").write_text(
        "namespace W\ntheorem_wanted sturm : True\nalias ofSturm := sturm\nend W\n", encoding="utf-8"
    )

    assert _finding_map(blueprint, lean_root=lean_root) == {
        "roadmap/proved.md": [
            (
                "lean-target-wanted",
                "lean target W.ofSturm is an alias of a theorem_wanted, which defers its proof or "
                "construction, so it cannot back proof: formalized",
            ),
            (
                "lean-target-wanted",
                "lean target W.sturm is a theorem_wanted, which defers its proof or construction, "
                "so it cannot back proof: formalized",
            ),
        ],
    }


def test_audit_reports_lean_targets_declared_deprecated(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    targets = {
        "same-line.md": "Project.sameLine",
        "line-above.md": "Project.lineAbove",
        "multi-line.md": "Project.multiLine",
        "public.md": "Project.publicOld",
        "fresh.md": "Project.fresh",
        "decoy.md": "Project.decoy",
        "after-previous.md": "Project.afterPrevious",
        "old-alias.md": "Project.oldAlias",
        "after-alias.md": "Project.afterAlias",
        "twin.md": "Project.twin",
    }
    for relative, name in targets.items():
        _article(blueprint, relative, declaration="theorem", statement="formalized", lean=name)
    lean_root = tmp_path / "lean"
    lean_root.mkdir()
    # The public declaration beside an earlier private twin is the one checked.
    (lean_root / "A.lean").write_text("private def Project.twin : Nat := 1\n", encoding="utf-8")
    source = [
        "theorem Project.fresh : True := trivial",
        "",
        '@[deprecated Project.fresh (since := "2025-01-01")] theorem Project.sameLine : True := trivial',
        "",
        "/-- Kept for one release. -/",
        "@[simp]",
        '@[deprecated Project.fresh (since := "2025-01-01")]',
        "protected theorem Project.lineAbove : True := trivial",
        "",
        "@[simp,",
        '  deprecated "use [Project.fresh] instead" (since := "2025-01-01")]',
        "-- removed after the next release",
        "theorem Project.multiLine : True := trivial",
        "",
        "@[deprecated Project.fresh]",
        "public theorem Project.publicOld : True := trivial",
        "",
        '-- @[deprecated Project.fresh (since := "2025-01-01")]',
        "/- @[deprecated Project.fresh] -/",
        '@[to_additive "deprecated", deprecated_alias]',
        "theorem Project.decoy : True := by",
        '  have : "@[deprecated]" = "@[deprecated]" := rfl',
        "  trivial",
        "",
        # An earlier declaration's attributes stay with it, indexed or not.
        "@[deprecated Project.fresh] theorem Project.previous : True := trivial",
        "theorem Project.afterPrevious : True := trivial",
        "",
        "@[deprecated Project.fresh]",
        "alias Project.oldAlias := Project.fresh",
        "theorem Project.afterAlias : True := trivial",
        "theorem Project.twin : True := trivial",
    ]
    (lean_root / "Old.lean").write_text("\n".join(source) + "\n", encoding="utf-8")

    without_lean = _finding_map(blueprint)
    with_lean = _finding_map(blueprint, lean_root=lean_root)

    def deprecated(name: str) -> list[tuple[str, str]]:
        return [("lean-target-deprecated", f"lean target {name} is deprecated; point lean: at its replacement")]

    assert without_lean == {}
    assert with_lean == {
        "roadmap/same-line.md": deprecated("Project.sameLine"),
        "roadmap/line-above.md": deprecated("Project.lineAbove"),
        "roadmap/multi-line.md": deprecated("Project.multiLine"),
        "roadmap/public.md": deprecated("Project.publicOld"),
        "roadmap/old-alias.md": deprecated("Project.oldAlias"),
    }


def test_audit_resolves_an_alias_s_target_as_lean_does(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    # Each intent is wrong for the declaration the alias reaches, so every
    # alias the audit resolves shows as a finding. The last five cannot be
    # placed, so any intent matches them.
    targets = {
        "same-namespace.md": ("definition", "Project.sameNamespace"),
        "chained.md": ("theorem", "Project.chained"),
        "private.md": ("definition", "Project.revealed"),
        "later.md": ("definition", "Project.early"),
        "iff.md": ("definition", "Project.forward"),
        "local-iff.md": ("definition", "Project.axForward"),
        "alias-of-iff.md": ("definition", "Project.axForward'"),
        "inner-first.md": ("definition", "Project.Inner.innerFirst"),
        "protected.md": ("definition", "Project.skipsProtected"),
        "outer-only.md": ("definition", "Project.Inner.outerOnly"),
        "other-file.md": ("definition", "Project.remote"),
        "shadowed.md": ("theorem", "Nat.myLemma"),
        "external.md": ("definition", "Project.external"),
    }
    for relative, (declaration, name) in targets.items():
        _article(blueprint, relative, declaration=declaration, statement="formalized", lean=name)
    lean_root = tmp_path / "lean"
    lean_root.mkdir()
    source = [
        "theorem t : True := trivial",
        "theorem later : True := trivial",
        "def succ_le_succ : Nat := 0",
        "namespace Project",
        "theorem base : True := trivial",
        "def value : Nat := 0",
        "protected def t : Nat := 0",
        "private theorem secret : True := trivial",
        "axiom ax_iff : True ↔ True",
        "alias sameNamespace := base",
        "alias middle := value",
        "alias chained := middle",
        "alias revealed := secret",
        # `Project.later` does not exist yet where the alias is elaborated.
        "alias early := later",
        "def later : Nat := 0",
        # Batteries makes each name of an iff alias a theorem, and an alias of one.
        "alias ⟨forward, _⟩ := Nat.lt_iff_add_one_le",
        "alias ⟨axForward, _⟩ := ax_iff",
        "alias axForward' := axForward",
        # Lean skips `Project.t` here unless the module system made it private.
        "alias skipsProtected := t",
        "alias external := Nat.succ_le_succ",
        "namespace Inner",
        "theorem value : True := trivial",
        "alias innerFirst := value",
        "alias outerOnly := base",
        "end Inner",
        "end Project",
        # Lean means Mathlib's `Nat.succ_le_succ` here, not the root `def`.
        "namespace Nat",
        "alias myLemma := succ_le_succ",
        "end Nat",
    ]
    (lean_root / "Aliases.lean").write_text("\n".join(source) + "\n", encoding="utf-8")
    # Below `Project.base`'s line, so only the file tells them apart.
    (lean_root / "Other.lean").write_text(
        "\n" * 9 + "namespace Project\nalias remote := base\nend Project\n", encoding="utf-8"
    )

    def mismatch(kind: str, intent: str) -> list[tuple[str, str]]:
        reason = f"Lean target kind alias of {kind} does not match declaration intent {intent}"
        return [("lean-target-kind-mismatch", reason)]

    assert _finding_map(blueprint, lean_root=lean_root) == {
        "roadmap/same-namespace.md": mismatch("theorem", "definition"),
        "roadmap/chained.md": mismatch("def", "theorem"),
        "roadmap/private.md": mismatch("theorem", "definition"),
        "roadmap/later.md": mismatch("theorem", "definition"),
        "roadmap/iff.md": mismatch("theorem", "definition"),
        "roadmap/local-iff.md": mismatch("theorem", "definition"),
        "roadmap/alias-of-iff.md": mismatch("theorem", "definition"),
        "roadmap/inner-first.md": mismatch("theorem", "definition"),
    }


def test_audit_reads_an_alias_s_limits_and_wanted_command_from_its_target(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    _article(blueprint, "small.md", declaration="theorem", statement="formalized", lean="Project.small")
    _article(
        blueprint, "pending.md", declaration="theorem", statement="formalized", proof="formalized", lean="Project.ofWanted"
    )
    _article(blueprint, "forward.md", declaration="theorem", statement="formalized", lean="Project.bigForward")
    _article(blueprint, "wide.md", declaration="theorem", statement="formalized", lean="wide")
    _article(blueprint, "good.md", declaration="theorem", statement="formalized", proof="formalized", lean="N.good")
    lean_root = tmp_path / "lean"
    lean_root.mkdir()
    source = [
        "namespace Project",
        "set_option maxHeartbeats 0 in",
        "theorem big : True := by",
        "  trivial",
        "alias small := big",
        "theorem_wanted pending : True",
        "alias ofWanted := pending",
        "set_option maxHeartbeats 0 in",
        "theorem big_iff : True ↔ True := Iff.rfl",
        "alias ⟨bigForward, _⟩ := big_iff",
        "end Project",
    ]
    (lean_root / "Aliases.lean").write_text("\n".join(source) + "\n", encoding="utf-8")
    # An alias the index cannot place still has its own limits.
    (lean_root / "Wide.lean").write_text("set_option maxHeartbeats 400000\nalias wide := Nat.succ_le_succ\n", encoding="utf-8")
    # B.lean declares its `N.aux` only after the alias and A.lean declares one
    # too, so the index cannot place the alias and reads no limit for it.
    (lean_root / "A.lean").write_text("namespace N\nprivate theorem aux : True := trivial\nend N\n", encoding="utf-8")
    (lean_root / "B.lean").write_text(
        "set_option maxHeartbeats 0 in\ntheorem aux : True := trivial\n"
        "namespace N\nalias good := aux\nprivate theorem aux : True := trivial\nend N\n",
        encoding="utf-8",
    )

    assert _finding_map(blueprint, lean_root=lean_root) == {
        "roadmap/small.md": [
            (
                "lean-target-unbounded-limit",
                "lean target Project.big has no maxHeartbeats limit: `set_option maxHeartbeats 0` at "
                "Aliases.lean:2; set a finite limit",
            )
        ],
        "roadmap/pending.md": [
            (
                "lean-target-wanted",
                "lean target Project.ofWanted is an alias of a theorem_wanted, which defers its proof or "
                "construction, so it cannot back proof: formalized",
            )
        ],
        "roadmap/forward.md": [
            (
                "lean-target-unbounded-limit",
                "lean target Project.big_iff has no maxHeartbeats limit: `set_option maxHeartbeats 0` at "
                "Aliases.lean:8; set a finite limit",
            )
        ],
        "roadmap/wide.md": [
            (
                "lean-target-unscoped-limit",
                "lean target wide inherits the file-wide `set_option maxHeartbeats 400000` at Wide.lean:1; "
                "put `set_option maxHeartbeats N in` on the declarations that need it",
            )
        ],
    }


def test_audit_measures_an_alias_by_its_target_s_span(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    # The target named beside its alias still counts once.
    _proved_articles(blueprint, _OUTLIER_SPANS, big="Project.bigAlias Project.big")
    lean_root = _lean_project(tmp_path, _OUTLIER_SPANS)
    with (lean_root / "big.lean").open("a", encoding="utf-8") as source:
        source.write("alias Project.bigAlias := Project.big\n")

    assert _finding_map(blueprint, lean_root=lean_root) == {}
    assert _warning_map(blueprint, lean_root=lean_root) == {"roadmap/big.md": [_TOO_LARGE]}


def test_a_source_span_ends_at_its_own_file_s_next_declaration(tmp_path: Path) -> None:
    # B.lean's X.foo bounds X.bar, though A.lean declares an X.foo too.
    root = tmp_path / "lean"
    root.mkdir()
    (root / "A.lean").write_text("theorem X.foo : True := trivial\n", encoding="utf-8")
    (root / "B.lean").write_text(
        "theorem X.bar : True := trivial\n" + "\n" * 8 + "theorem X.foo : True := trivial\n" + "\n" * 9
        + "theorem X.baz : True := trivial\n",
        encoding="utf-8",
    )

    index = index_project(root)
    assert audit_module._source_spans(index)[index.find("X.bar")] == 9


def test_a_field_does_not_end_its_structure_s_source_span(tmp_path: Path) -> None:
    lean_root = tmp_path / "lean"
    lean_root.mkdir()
    (lean_root / "Entry.lean").write_text(
        "structure Entry where\n  value : Nat\n  label : String\n\ntheorem after : True := trivial\n",
        encoding="utf-8",
    )

    spans = audit_module._source_spans(index_project(lean_root))
    assert {declaration.name: span for declaration, span in spans.items()} == {
        "Entry": 4,
        "Entry.value": 1,
        "Entry.label": 1,
        "after": 1,
    }


def test_a_field_s_limits_come_from_the_structure_in_its_own_file(tmp_path: Path) -> None:
    """The structure's name may be declared elsewhere too, and a quoted field name may hold a dot."""
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    _article(blueprint, "value.md", declaration="def", statement="formalized", lean="Big.value")
    _article(blueprint, "quoted.md", declaration="def", statement="formalized", lean="Big.«a.b»")
    lean_root = tmp_path / "lean"
    lean_root.mkdir()
    (lean_root / "A.lean").write_text(
        "set_option maxHeartbeats 0 in\nstructure Big where\n  value : Nat\n  «a.b» : Nat\n", encoding="utf-8"
    )
    # B.lean's structure starts below A.lean's, but it is not the field's.
    (lean_root / "B.lean").write_text(
        "theorem pad : True := trivial\n\nstructure Big where\n  other : Nat\n", encoding="utf-8"
    )

    reason = "lean target {} has no maxHeartbeats limit: `set_option maxHeartbeats 0` at A.lean:1; set a finite limit"
    assert _finding_map(blueprint, lean_root=lean_root) == {
        "roadmap/value.md": [("lean-target-unbounded-limit", reason.format("Big.value"))],
        "roadmap/quoted.md": [("lean-target-unbounded-limit", reason.format("Big.«a.b»"))],
    }


def test_an_alias_ends_the_source_span_of_the_declaration_above_it(tmp_path: Path) -> None:
    lean_root = tmp_path / "lean"
    lean_root.mkdir()
    (lean_root / "Big.lean").write_text(
        "theorem big : True := by\n  trivial\nalias small := big\n\n", encoding="utf-8"
    )

    spans = audit_module._source_spans(index_project(lean_root))
    assert {declaration.name: span for declaration, span in spans.items()} == {"big": 2, "small": 2}


def test_a_private_twin_ends_the_source_span_of_the_declaration_above_it(tmp_path: Path) -> None:
    lean_root = tmp_path / "lean"
    lean_root.mkdir()
    # The public twin sorts before Big.lean.
    (lean_root / "A.lean").write_text("theorem helper : True := trivial\n", encoding="utf-8")
    (lean_root / "Big.lean").write_text(
        "theorem big : True := by\n  trivial\nprivate theorem helper : True := by\n  trivial\n", encoding="utf-8"
    )

    spans = audit_module._source_spans(index_project(lean_root))
    assert sorted((key.path.as_posix(), key.line, span) for key, span in spans.items()) == [
        ("A.lean", 1, 1),
        ("Big.lean", 1, 2),
        ("Big.lean", 3, 2),
    ]


def test_audit_reports_unbounded_and_inherited_elaboration_limits(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    names = (
        "fileWide",
        "scoped",
        "chained",
        "consumer",
        "afterConsumer",
        "lowered",
        "sectionWide",
        "afterSection",
        "unbounded",
    )
    for name in names:
        _article(blueprint, f"{name}.md", declaration="theorem", statement="formalized", lean=f"Project.{name}")
    lean_root = tmp_path / "lean"
    lean_root.mkdir()
    source = [
        "set_option maxHeartbeats 800000",
        "",
        "namespace Project",
        "",
        "theorem fileWide : True := trivial",
        "",
        "set_option maxHeartbeats 400000 in",
        "-- `simp` needs the extra budget here",
        "theorem scoped : True := trivial",
        "",
        "open Nat in",
        "set_option synthInstance.maxHeartbeats 0 in",
        "theorem chained : True := trivial",
        "",
        # A wrapper reaches only the next declaration.
        "set_option maxHeartbeats 400000 in",
        "theorem consumer : True := trivial",
        "theorem afterConsumer : True := trivial",
        "",
        "section",
        "set_option maxHeartbeats 100000",
        "theorem lowered : True := by",
        "  set_option maxHeartbeats 0 in",
        "  trivial",
        "end",
        "",
        "end Project",
        "",
        "@[expose] public noncomputable section",
        "set_option maxRecDepth 4096",
        "theorem Project.sectionWide : True := trivial",
        "end",
        "",
        "-- set_option maxHeartbeats 0",
        "theorem Project.afterSection : True := trivial",
        "",
        "set_option maxHeartbeats 0",
        "set_option maxHeartbeats 0",
        "theorem Project.unbounded : True := trivial",
    ]
    (lean_root / "Limits.lean").write_text("\n".join(source) + "\n", encoding="utf-8")

    def unscoped(name: str, scope: str, option: str, line: int) -> tuple[str, str]:
        return (
            "lean-target-unscoped-limit",
            f"lean target Project.{name} inherits the {scope}-wide `set_option {option}` at Limits.lean:{line}; "
            f"put `set_option {option.split()[0]} N in` on the declarations that need it",
        )

    def unbounded(name: str, option: str, line: int) -> tuple[str, str]:
        return (
            "lean-target-unbounded-limit",
            f"lean target Project.{name} has no {option} limit: `set_option {option} 0` at Limits.lean:{line}; "
            "set a finite limit",
        )

    file_wide = ("file", "maxHeartbeats 800000", 1)
    assert _finding_map(blueprint) == {}
    assert _finding_map(blueprint, lean_root=lean_root) == {
        "roadmap/fileWide.md": [unscoped("fileWide", *file_wide)],
        "roadmap/chained.md": [
            unbounded("chained", "synthInstance.maxHeartbeats", 12),
            unscoped("chained", *file_wide),
        ],
        "roadmap/afterConsumer.md": [unscoped("afterConsumer", *file_wide)],
        "roadmap/lowered.md": [unbounded("lowered", "maxHeartbeats", 22)],
        "roadmap/sectionWide.md": [
            unscoped("sectionWide", *file_wide),
            unscoped("sectionWide", "section", "maxRecDepth 4096", 29),
        ],
        "roadmap/afterSection.md": [unscoped("afterSection", *file_wide)],
        "roadmap/unbounded.md": [unbounded("unbounded", "maxHeartbeats", 37)],
    }


def test_the_limit_scan_reads_commands_at_the_declaration_s_indentation() -> None:
    # This file indents its commands inside the namespace. A later wrapper is
    # not part of an earlier proof, and settings at that indentation count.
    lines = [
        "namespace Project",
        "  set_option maxHeartbeats 800000",
        "  theorem first : True := trivial",
        "",
        "  set_option maxHeartbeats 0 in",
        "  theorem second : True := by",
        "    set_option maxRecDepth 2000 in",
        "    trivial",
        "end Project",
    ]

    def found(line: int) -> list[tuple[str, int, str]]:
        return [(setting.option, setting.value, setting.scope) for setting in limits_in_force(lines, line)]

    assert found(3) == [("maxHeartbeats", 800000, "section")]
    assert found(6) == [("maxHeartbeats", 0, "declaration"), ("maxRecDepth", 2000, "proof")]


def test_the_limit_scan_closes_one_scope_per_name_component() -> None:
    # `end B` after `namespace A.B` leaves A open, and `end C.D` closes C too.
    lines = [
        "namespace A.B",
        "end B",
        "set_option maxHeartbeats 0",
        "theorem inside : True := trivial",
        "end A",
        "theorem after : True := trivial",
        "namespace C",
        "set_option maxRecDepth 4096",
        "namespace D",
        "end C.D",
        "theorem later : True := trivial",
        "namespace O",
        "namespace «a.b c»",
        "end «a.b c»",
        "set_option maxHeartbeats 0",
        "end O",
        "theorem last : True := trivial",
    ]

    def found(line: int) -> list[tuple[str, int, str]]:
        return [(setting.option, setting.value, setting.scope) for setting in limits_in_force(lines, line)]

    assert found(4) == [("maxHeartbeats", 0, "section")]
    assert found(6) == []
    assert found(11) == []
    assert found(17) == []


def test_the_limit_scan_reads_several_indentations_in_one_batch() -> None:
    # A catalog asks for all its declarations in a file at once, and this file
    # indents the one inside its namespace.
    lines = [
        "set_option maxHeartbeats 800000",
        "namespace Project",
        "  set_option maxRecDepth 4096",
        "  theorem inner : True := by",
        "    set_option maxHeartbeats 0 in",
        "    trivial",
        "end Project",
        "set_option synthInstance.maxHeartbeats 0 in",
        "theorem outer : True := trivial",
    ]
    found = limits_by_line(lines, (4, 9))

    def settings(line: int) -> list[tuple[str, int, int, str]]:
        return [(setting.option, setting.value, setting.line, setting.scope) for setting in found[line]]

    assert settings(4) == [
        ("maxHeartbeats", 800000, 1, "file"),
        ("maxRecDepth", 4096, 3, "section"),
        ("maxHeartbeats", 0, 5, "proof"),
    ]
    assert settings(9) == [
        ("maxHeartbeats", 800000, 1, "file"),
        ("synthInstance.maxHeartbeats", 0, 8, "declaration"),
    ]


def test_audit_warns_once_per_catalog_and_code_about_elaboration_limits(tmp_path: Path) -> None:
    """A catalog inventories code that already exists, so its limits never fail the audit.

    By path, inventory-extra.md sorts before inventory.md, although node
    inventory sorts before node inventory-extra.
    """
    blueprint = tmp_path / "blueprint"
    _coverage(
        blueprint,
        "| Area | Coverage | Evidence |\n"
        "| --- | --- | --- |\n"
        "| Existing module | INVENTORIED | [Inventory](../roadmap/inventory.md), "
        "[Extra](../roadmap/inventory-extra.md), [Scoped](../roadmap/scoped.md) |",
    )
    ledger = blueprint / "sources" / "ledger.md"
    ledger.parent.mkdir(parents=True)
    ledger.write_text("# Module declarations\n", encoding="utf-8")
    catalogs = {
        # A name listed twice counts once, and one that does not resolve not at all.
        "inventory.md": "Inv.delta Inv.alpha Inv.gamma Inv.beta Inv.alpha Inv.missing",
        "inventory-extra.md": "Inv.gamma Inv.alpha",
        "scoped.md": "Inv.gamma",
    }
    for relative, names in catalogs.items():
        _article(blueprint, relative, catalog="module", lean=names, sources=("../sources/ledger.md",))
    _article(blueprint, "beta.md", declaration="theorem", statement="formalized", lean="Inv.beta")
    lean_root = tmp_path / "lean"
    lean_root.mkdir()
    source = [
        "set_option maxHeartbeats 800000",
        "namespace Inv",
        "theorem alpha : True := trivial",
        "set_option synthInstance.maxHeartbeats 0 in",
        "theorem beta : True := trivial",
        "set_option maxHeartbeats 400000 in",
        "theorem gamma : True := trivial",
        "section",
        "set_option maxRecDepth 4096",
        "theorem delta : True := by",
        "  set_option maxHeartbeats 0 in",
        "  trivial",
        "end",
        "end Inv",
    ]
    (lean_root / "Inv.lean").write_text("\n".join(source) + "\n", encoding="utf-8")

    result = audit_blueprint(blueprint, lean_root=lean_root)

    # A declaration article's limits stay findings.
    assert [(finding.article_path, finding.code) for finding in result.findings] == [
        ("roadmap/beta.md", "lean-target-unbounded-limit"),
        ("roadmap/beta.md", "lean-target-unscoped-limit"),
        ("roadmap/inventory.md", "lean-target-not-found"),
    ]

    def limit(name: str, option: str, value: int, line: int, scope: str) -> DeclarationLimit:
        return DeclarationLimit(f"Inv.{name}", option, value, f"Inv.lean:{line}", scope)

    file_wide = ("maxHeartbeats", 800000, 1, "file")
    inherit = "catalogued declarations inherit a file- or section-wide raised"
    assert result.warnings == (
        AuditWarning(
            "roadmap/inventory-extra.md",
            "catalog-unscoped-limit",
            "1 of 2 catalogued declarations inherits a file- or section-wide raised maxHeartbeats limit "
            "(Inv.alpha at Inv.lean:1); existing code: change it only on request, and "
            "`set_option maxHeartbeats N in` on the declarations that need it must pass a rebuild",
            (limit("alpha", *file_wide),),
        ),
        AuditWarning(
            "roadmap/inventory.md",
            "catalog-unbounded-limit",
            "2 of 4 catalogued declarations have no maxHeartbeats limit or no synthInstance.maxHeartbeats "
            "limit (Inv.beta at Inv.lean:4 and 1 more); existing code: change it only on request, and "
            "a finite limit must pass a rebuild",
            (
                limit("beta", "synthInstance.maxHeartbeats", 0, 4, "declaration"),
                limit("delta", "maxHeartbeats", 0, 11, "proof"),
            ),
        ),
        AuditWarning(
            "roadmap/inventory.md",
            "catalog-unscoped-limit",
            f"3 of 4 {inherit} maxHeartbeats or maxRecDepth limit (Inv.alpha at Inv.lean:1 and 2 more); "
            "existing code: change it only on request, and `set_option maxHeartbeats N in` or "
            "`set_option maxRecDepth N in` on the declarations that need it must pass a rebuild",
            (
                limit("alpha", *file_wide),
                limit("beta", *file_wide),
                limit("delta", *file_wide),
                limit("delta", "maxRecDepth", 4096, 9, "section"),
            ),
        ),
    )
    assert json.loads(result.to_json()) == result.as_dict()


def test_a_catalog_reads_an_alias_s_limits_from_its_target(tmp_path: Path) -> None:
    """An alias has its target's limits, and an alias listed beside its target counts once."""
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    _article(blueprint, "alias.md", catalog="module", lean="P.small")
    _article(blueprint, "both.md", catalog="module", lean="P.small P.big")
    lean_root = tmp_path / "lean"
    lean_root.mkdir()
    (lean_root / "Big.lean").write_text(
        "namespace P\nset_option maxHeartbeats 0 in\ntheorem big : True := trivial\nalias small := big\nend P\n",
        encoding="utf-8",
    )
    message = (
        "1 of 1 catalogued declaration has no maxHeartbeats limit (P.big at Big.lean:2); "
        "existing code: change it only on request, and a finite limit must pass a rebuild"
    )
    limit = (DeclarationLimit("P.big", "maxHeartbeats", 0, "Big.lean:2", "declaration"),)

    assert audit_blueprint(blueprint, lean_root=lean_root).warnings == (
        AuditWarning("roadmap/alias.md", "catalog-unbounded-limit", message, limit),
        AuditWarning("roadmap/both.md", "catalog-unbounded-limit", message, limit),
    )


def test_audit_takes_a_structure_field_as_a_definition_or_a_theorem(tmp_path: Path) -> None:
    """Issue #498: a field's projection is a theorem when the field is a proposition, which the index cannot see."""
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    kinds = (("def", "value"), ("definition", "value"), ("theorem", "pos"), ("lemma", "pos"), ("structure", "value"))
    for declaration, field in kinds:
        lean = f"Project.Entry.{field}"
        _article(blueprint, f"{declaration}.md", declaration=declaration, statement="formalized", lean=lean)
    lean_root = tmp_path / "lean"
    lean_root.mkdir()
    (lean_root / "Entry.lean").write_text(
        "structure Project.Entry where\n  value : Nat\n  pos : 0 < value\n", encoding="utf-8"
    )

    assert _finding_map(blueprint, lean_root=lean_root) == {
        "roadmap/structure.md": [
            ("lean-target-kind-mismatch", "Lean target kind field does not match declaration intent structure")
        ]
    }


def test_audit_reads_a_field_s_elaboration_limits_at_its_structure(tmp_path: Path) -> None:
    """Lean elaborates a field with its structure, so the structure's `set_option ... in` covers it."""
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    _article(blueprint, "value.md", declaration="def", statement="formalized", lean="P.Big.value")
    _article(blueprint, "catalog.md", catalog="module", lean="P.Big.value")
    lean_root = tmp_path / "lean"
    lean_root.mkdir()
    (lean_root / "Big.lean").write_text(
        "namespace P\nset_option maxHeartbeats 0 in\nstructure Big where\n  value : Nat\nend P\n", encoding="utf-8"
    )

    result = audit_blueprint(blueprint, lean_root=lean_root)
    # The catalog's ledger and inventory findings are not this test's.
    assert [(item.code, item.reason) for item in result.findings if item.article_path == "roadmap/value.md"] == [
        (
            "lean-target-unbounded-limit",
            "lean target P.Big.value has no maxHeartbeats limit: `set_option maxHeartbeats 0` at Big.lean:2; "
            "set a finite limit",
        )
    ]
    limit = (DeclarationLimit("P.Big.value", "maxHeartbeats", 0, "Big.lean:2", "declaration"),)
    assert [(warning.code, warning.declarations) for warning in result.warnings] == [("catalog-unbounded-limit", limit)]


def test_a_field_does_not_take_its_structure_s_deprecation(tmp_path: Path) -> None:
    """Lean puts a structure's attributes on the structure alone, even when a field shares its line."""
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    _article(blueprint, "b.md", declaration="structure", statement="formalized", lean="P.B")
    for name in ("B.toA", "B.b", "Q.q"):
        _article(blueprint, f"{name.lower()}.md", declaration="def", statement="formalized", lean=f"P.{name}")
    lean_root = tmp_path / "lean"
    lean_root.mkdir()
    deprecated = '@[deprecated "use C" (since := "2026-01-01")]'
    (lean_root / "D.lean").write_text(
        f"namespace P\n{deprecated}\nstructure B extends toA : A where\n  b : Nat\n"
        f"{deprecated}\nstructure Q where q : Nat\nend P\n",
        encoding="utf-8",
    )

    assert _finding_map(blueprint, lean_root=lean_root) == {
        "roadmap/b.md": [("lean-target-deprecated", "lean target P.B is deprecated; point lean: at its replacement")]
    }


def test_audit_checks_irreducible_def_kinds(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    kinds = (("def", "sealed"), ("definition", "sealed"), ("irreducible_def", "sealed"), ("irreducible_def", "plain"))
    for declaration, target in kinds:
        lean = f"Project.{target}"
        _article(blueprint, f"{declaration}-{target}.md", declaration=declaration, statement="formalized", lean=lean)
    lean_root = tmp_path / "lean"
    lean_root.mkdir()
    (lean_root / "Value.lean").write_text(
        "irreducible_def Project.sealed : Nat := 1\ndef Project.plain : Nat := 1\n", encoding="utf-8"
    )

    assert _finding_map(blueprint, lean_root=lean_root) == {
        "roadmap/irreducible_def-plain.md": [
            ("lean-target-kind-mismatch", "Lean target kind def does not match declaration intent irreducible_def")
        ]
    }


def test_audit_reports_invalid_lean_root_once(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    _article(
        blueprint,
        "result.md",
        declaration="theorem",
        statement="formalized",
        lean="Project.result",
    )

    result = audit_blueprint(blueprint, lean_root=tmp_path / "absent")

    assert [(finding.article_path, finding.code) for finding in result.findings] == [
        (".", "invalid-lean-root")
    ]


def test_audit_reports_coverage_gaps_provable_from_files(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _article(blueprint, "result.md", declaration="theorem")

    missing = audit_blueprint(blueprint)
    assert [(finding.article_path, finding.code) for finding in missing.findings] == [
        ("coverage/README.md", "missing-coverage-contract")
    ]

    _coverage(
        blueprint,
        "| Area | Coverage | Evidence |\n"
        "| --- | --- | --- |\n"
        "| Completed result | MAPPED | [Missing](../roadmap/nope.md) |\n"
        "| Experiments | OUT | [Remote](//example.invalid/coverage) |",
    )
    findings = _finding_map(blueprint)["coverage/README.md"]

    assert findings == [
        ("coverage-not-found", "coverage link does not resolve to a file: '../roadmap/nope.md' (line 5)"),
        (
            "declared-coverage-gap",
            "coverage area 'Completed result' is mapped but not dispositioned (line 5)",
        ),
        (
            "unsupported-coverage-link",
            "coverage link uses a network location: '//example.invalid/coverage' (line 6)",
        ),
    ]


def test_unreadable_coverage_reason_is_stable(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _article(blueprint, "result.md", declaration="theorem")
    coverage = _coverage(blueprint)
    coverage.write_bytes(b"\xff")

    result = audit_blueprint(blueprint)

    finding = next(item for item in result.findings if item.code == "invalid-coverage-contract")
    assert finding.reason == "coverage contract cannot be read as UTF-8"
    assert not any(item.code == "unreadable-coverage-file" for item in result.findings)
    assert str(tmp_path) not in result.to_json()


def test_audit_checks_all_supplemental_coverage_markdown(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _article(blueprint, "result.md", declaration="theorem")
    _coverage(blueprint)
    notes = blueprint / "coverage" / "notes" / "details.md"
    notes.parent.mkdir(parents=True)
    notes.write_text("[Missing](../../roadmap/absent.md)\n", encoding="utf-8")
    (blueprint / "coverage" / "binary.md").write_bytes(b"\xff")

    findings = _finding_map(blueprint)

    assert findings["coverage/binary.md"] == [
        ("unreadable-coverage-file", "coverage file cannot be read as UTF-8")
    ]
    assert findings["coverage/notes/details.md"] == [
        (
            "coverage-not-found",
            "coverage link does not resolve to a file: '../../roadmap/absent.md' (line 1)",
        )
    ]


def test_a_coverage_file_that_cannot_be_examined_is_unreadable_on_every_python(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # As in a coverage folder that may be listed but not searched. From Python 3.14, is_file() gives False for such
    # a file, so audit skipped it; before 3.14 it raised out of audit.
    blueprint = tmp_path / "blueprint"
    _article(blueprint, "result.md", declaration="theorem")
    _coverage(blueprint)
    locked = blueprint / "coverage" / "notes" / "locked.md"
    locked.parent.mkdir(parents=True)
    locked.write_text("# Locked\n", encoding="utf-8")
    unexaminable(monkeypatch, locked)
    read_text = Path.read_text

    def locked_read_text(self: Path, *args, **kwargs) -> str:
        if self == locked:
            raise PermissionError(errno.EACCES, os.strerror(errno.EACCES), str(self))
        return read_text(self, *args, **kwargs)

    monkeypatch.setattr(Path, "read_text", locked_read_text)

    assert _finding_map(blueprint)["coverage/notes/locked.md"] == [
        ("unreadable-coverage-file", "coverage file cannot be read as UTF-8")
    ]


def test_supplemental_coverage_checks_run_when_contract_is_invalid(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _article(blueprint, "result.md", declaration="theorem")
    _coverage(blueprint, "not a contract")
    notes = blueprint / "coverage" / "notes.md"
    notes.write_text(
        "| Area | Coverage | Evidence |\n"
        "| --- | --- | --- |\n"
        "| Supplemental | OUT | [Missing](../roadmap/absent.md) |\n",
        encoding="utf-8",
    )

    findings = _finding_map(blueprint)

    assert [code for code, _ in findings["coverage/README.md"]] == [
        "invalid-coverage-contract"
    ]
    assert findings["coverage/notes.md"] == [
        (
            "coverage-not-found",
            "coverage link does not resolve to a file: '../roadmap/absent.md' (line 3)",
        )
    ]


def test_invalid_blueprint_result_does_not_leak_host_path(tmp_path: Path) -> None:
    result = audit_blueprint(tmp_path / "absent")

    assert not result.clean
    assert str(tmp_path) not in result.to_json()
    assert len(result.findings) == 1
    assert result.findings[0].article_path == "."
    assert result.findings[0].reason == "blueprint directory does not exist: ."


def test_audit_preserves_valid_coverage_when_graph_is_invalid(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    _article(blueprint, "bad.md", declaration="theorem")
    (blueprint / "roadmap/bad.md").write_text("No title\n", encoding="utf-8")

    result = audit_blueprint(blueprint)

    assert result.coverage is not None
    assert result.coverage.counts["OUT"] == 1
    assert any(finding.code == "invalid-graph" for finding in result.findings)


def test_audit_returns_graph_validation_errors_with_article_paths(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    _article(blueprint, "bad.md", declaration="theorem")
    path = blueprint / "roadmap" / "bad.md"
    path.write_text("---\n---\nNo H1\n", encoding="utf-8")

    result = audit_blueprint(blueprint)

    assert not result.clean
    assert result.findings[0].article_path == "roadmap/bad.md"
    assert result.findings[0].code == "invalid-graph"
    assert result.findings[0].reason == "bad: missing H1 title"
    assert json.loads(result.to_json()) == result.as_dict()


@pytest.mark.skipif(not hasattr(os, "geteuid") or os.geteuid() == 0, reason="permissions do not bind root")
def test_audit_reports_a_chapter_it_can_list_but_not_enter(tmp_path: Path) -> None:
    """Checking each page raised a traceback, in load_graph and again in audit's search for its article path."""
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    _article(blueprint, "chapter/result.md", declaration="theorem")
    chapter = blueprint / "roadmap" / "chapter"
    chapter.chmod(0o644)
    try:
        result = audit_blueprint(blueprint)
    finally:
        chapter.chmod(0o755)

    assert [(finding.article_path, finding.code, finding.reason) for finding in result.findings] == [
        (
            f"roadmap/chapter/{name}",
            "invalid-graph",
            f"chapter/{name}: cannot read roadmap page: [Errno 13] Permission denied: './roadmap/chapter/{name}'",
        )
        for name in ("README.md", "result.md")
    ]


def test_audit_points_a_noncanonical_readme_at_the_page_itself(tmp_path: Path) -> None:
    """A load error naming a page pointed at '<page>.md', here README.MD.md."""
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    _article(blueprint, "chapter/result.md", declaration="theorem")
    chapter = blueprint / "roadmap" / "chapter"
    (chapter / "README.md").rename(chapter / "README.MD")

    result = audit_blueprint(blueprint)

    assert [finding.article_path for finding in result.findings if finding.reason.startswith("chapter/README.MD:")] == [
        "roadmap/chapter/README.MD"
    ]


@pytest.mark.parametrize(
    ("metadata", "leaves", "limit"),
    [
        pytest.param({}, 25, 24, id="chapter"),
        pytest.param({"navigation": "module"}, 120, 120, id="module-page-at-the-explorer-limit"),
        pytest.param({"navigation": "module"}, 121, 120, id="module-page-over-the-explorer-limit"),
    ],
)
def test_audit_limits_a_chapter_to_24_articles_and_a_module_page_to_what_the_explorer_maps(
    tmp_path: Path, metadata: dict[str, str], leaves: int, limit: int
) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    _article(blueprint, "README.md", depends=False)
    _article(blueprint, "chapter/README.md", depends=False, **metadata)
    for index in range(leaves):
        _article(blueprint, f"chapter/unit-{index:03d}.md", declaration="theorem")

    findings = _finding_map(blueprint).get("roadmap/chapter/README.md", [])

    assert findings == (
        []
        if leaves <= limit
        else [
            (
                "overfull-container",
                f"article directly contains {leaves} articles, more than the {limit}-article limit; "
                "group them into chapters",
            )
        ]
    )


def test_audit_allows_a_wide_repository_subject_index(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    _article(blueprint, "README.md", depends=False)
    for index in range(33):
        _article(blueprint, f"subject-{index:02d}/README.md", depends=False)

    assert audit_blueprint(blueprint).clean


@pytest.mark.parametrize(
    ("per_part", "warned"), [pytest.param(15, False, id="30-parts"), pytest.param(16, True, id="32-parts")]
)
def test_audit_warns_at_a_level_wider_than_the_project_map_shows(tmp_path: Path, per_part: int, warned: bool) -> None:
    # Two transparent parts lend their folders to the chapter, which holds 2 articles directly but draws 2 * per_part
    # parts in the map; the root, whose 33 subjects the map groups by area, is not counted.
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    _article(blueprint, "README.md", depends=False)
    _article(blueprint, "chapter/README.md", depends=False)
    for part in (1, 2):
        _article(blueprint, f"chapter/part-0{part}/README.md", depends=False, navigation="transparent")
        for index in range(per_part):
            _article(blueprint, f"chapter/part-0{part}/topic-{index:02d}/README.md", depends=False)
    for index in range(33):
        _article(blueprint, f"subject-{index:02d}/README.md", depends=False)

    result = audit_blueprint(blueprint)

    assert result.clean
    assert [
        (warning.article_path, warning.code, warning.message)
        for warning in result.warnings
        if warning.code == "map-overwide"
    ] == (
        [
            (
                "roadmap/chapter/README.md",
                "map-overwide",
                "32 parts directly below it, more than the 30 the project map shows at one level, so the map shows "
                "them in groups titled as pages of it; nest some of them in new folders",
            )
        ]
        if warned
        else []
    )


@pytest.mark.parametrize(
    ("chapters", "leaves", "limit"),
    [
        pytest.param(0, 25, 24, id="flat-root"),
        pytest.param(30, 1, 24, id="subject-index-with-a-leaf"),
        pytest.param(65, 0, 64, id="wide-subject-index"),
    ],
)
def test_audit_limits_the_root_as_a_subject_index_only_when_every_child_is_a_chapter(
    tmp_path: Path, chapters: int, leaves: int, limit: int
) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    _article(blueprint, "README.md", depends=False)
    for index in range(chapters):
        _article(blueprint, f"subject-{index:02d}/README.md", depends=False)
    for index in range(leaves):
        _article(blueprint, f"unit-{index:02d}.md", declaration="theorem")

    assert _finding_map(blueprint)["roadmap/README.md"] == [
        (
            "overfull-container",
            f"article directly contains {chapters + leaves} articles, more than the {limit}-article limit; "
            "group them into chapters",
        )
    ]


@pytest.mark.parametrize(
    ("spans", "warnings"),
    [
        pytest.param(_OUTLIER_SPANS, {"roadmap/big.md": [_TOO_LARGE]}, id="large-outlier"),
        # Every node clears the absolute floor, but none is an outlier here, so a
        # project whose units are uniformly long is not gated on its own norm.
        pytest.param({f"Project.long{index}": 300 for index in range(5)}, {}, id="uniformly-long"),
    ],
)
def test_audit_measures_node_size_against_the_project_rather_than_a_fixed_limit(
    tmp_path: Path, spans: dict[str, int], warnings: dict[str, list[tuple[str, str]]]
) -> None:
    blueprint = tmp_path / "blueprint"
    _proved_articles(blueprint, spans)
    lean_root = _lean_project(tmp_path, spans)

    assert audit_blueprint(blueprint, lean_root=lean_root).clean
    assert _warning_map(blueprint, lean_root=lean_root) == warnings


def test_unrelated_small_nodes_never_fail_the_audit_of_an_unchanged_node(tmp_path: Path) -> None:
    # Finished work landing elsewhere lowers the median, so a node nobody
    # touched crosses the limit, as in issue #429 (an unchanged 413-line node).
    blueprint = tmp_path / "blueprint"
    spans = {f"Project.mid{index}": 107 + index % 2 for index in range(10)} | {"Project.big": 413}
    _proved_articles(blueprint, spans)
    lean_root = _lean_project(tmp_path, spans)
    before = audit_blueprint(blueprint, lean_root=lean_root)
    cohort = {f"Project.cohort{index}": 40 for index in range(11)}
    _proved_articles(blueprint, cohort)
    _lean_project(tmp_path, cohort)

    after = audit_blueprint(blueprint, lean_root=lean_root)

    assert before.findings == after.findings
    assert before.clean and after.clean
    assert [warning.code for warning in before.warnings] == []
    assert [(warning.article_path, warning.code) for warning in after.warnings] == [
        ("roadmap/big.md", "node-too-large")
    ]


def test_audit_reads_deprecation_and_source_spans_from_the_captured_source_generation(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    blueprint = tmp_path / "blueprint"
    _proved_articles(blueprint, _OUTLIER_SPANS)
    lean_root = _lean_project(tmp_path, _OUTLIER_SPANS)
    big = lean_root / "big.lean"
    big.write_text("@[deprecated Project.fresh] " + big.read_text(encoding="utf-8"), encoding="utf-8")
    real_snapshot_project_sources = audit_module.snapshot_project_sources

    def snapshot_then_rewrite(root: Path):
        snapshot = real_snapshot_project_sources(root)
        big.write_text("theorem Project.big : True := trivial\n", encoding="utf-8")
        return snapshot

    monkeypatch.setattr(audit_module, "snapshot_project_sources", snapshot_then_rewrite)

    result = audit_blueprint(blueprint, lean_root=lean_root)

    assert [(finding.article_path, finding.code, finding.reason) for finding in result.findings] == [
        (
            "roadmap/big.md",
            "lean-target-deprecated",
            "lean target Project.big is deprecated; point lean: at its replacement",
        )
    ]
    assert [(warning.article_path, warning.code, warning.message) for warning in result.warnings] == [
        ("roadmap/big.md", *_TOO_LARGE)
    ]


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
def test_audit_reports_source_index_io_failure_without_host_details(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, reason: str | None, message: str
) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    _article(blueprint, "result.md", declaration="theorem", lean="Project.result")
    lean_root = tmp_path / "lean"
    lean_root.mkdir()

    def fail_snapshot(root: Path, **_kwargs):
        if reason is not None:
            raise LeanSourceError(reason)
        raise OSError(f"private host detail: {root}")

    monkeypatch.setattr(audit_module, "snapshot_project_sources", fail_snapshot)

    result = audit_blueprint(blueprint, lean_root=lean_root)

    assert [(finding.article_path, finding.code, finding.reason) for finding in result.findings] == [
        (".", "unreadable-lean-sources", message)
    ]
    assert str(tmp_path) not in result.to_json()


def test_audit_is_read_only_and_skips_a_hidden_coverage_file_as_render_does(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    _article(blueprint, "result.md", declaration="theorem")
    (blueprint / "coverage" / ".draft.md").write_text("[Gone](../roadmap/gone.md)\n", encoding="utf-8")
    before = {
        path.relative_to(blueprint).as_posix(): path.read_bytes()
        for path in sorted(blueprint.rglob("*"))
        if path.is_file()
    }

    result = audit_blueprint(blueprint)

    after = {
        path.relative_to(blueprint).as_posix(): path.read_bytes()
        for path in sorted(blueprint.rglob("*"))
        if path.is_file()
    }
    assert after == before
    assert "coverage/.draft.md" not in {finding.article_path for finding in result.findings}


@pytest.mark.parametrize(
    "prose",
    [
        "",
        "<!-- the statement goes here -->",
        "```lean\ntheorem draft : True := trivial\n```",
        "    theorem draft : True := trivial",
        "### Setting",
    ],
)
def test_audit_requires_statement_prose_outside_code_comments_and_headings(tmp_path: Path, prose: str) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    _article(blueprint, "chapter/result.md", prose=prose, declaration="theorem")

    codes = {code for code, _reason in _finding_map(blueprint)["roadmap/chapter/result.md"]}

    assert codes == {"missing-statement-text"}


@pytest.mark.parametrize(
    ("prose", "depends"),
    [
        ("### Setting\n\nLet $X$ be a set.", True),
        ("Let $X$ be a set.\n\n```lean\ntheorem draft : True := trivial\n```", True),
        pytest.param("A statement.\n\n## DEPENDS ON\n\nNone.", False, id="depends-heading-read-without-regard-to-case"),
    ],
)
def test_audit_accepts_a_statement_with_subheadings_or_code(tmp_path: Path, prose: str, depends: bool) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    _article(blueprint, "chapter/result.md", prose=prose, depends=depends, declaration="theorem")

    assert audit_blueprint(blueprint).clean


def test_audit_counts_statement_prose_written_above_the_title(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    path = _article(blueprint, "chapter/result.md", prose="", declaration="theorem")
    write_annotated(
        path,
        "---\ndeclaration: theorem\n---\n\nLet $X$ be a set.\n\n# Result\n\n## Depends on\n\nNone.\n",
    )

    assert audit_blueprint(blueprint).clean


def test_audit_ignores_a_depends_heading_that_is_not_published(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    _article(
        blueprint,
        "chapter/result.md",
        prose="A statement.\n\n```\n## Depends on\n```",
        depends=False,
        declaration="theorem",
    )

    codes = {code for code, _reason in _finding_map(blueprint)["roadmap/chapter/result.md"]}

    assert codes == {"missing-depends-section"}


def test_audit_reports_a_depends_section_lost_behind_an_unclosed_comment(tmp_path: Path) -> None:
    # The site shows the sections after an unclosed comment inside the theorem
    # box, so the audit must not call the article complete.
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    _article(blueprint, "chapter/result.md", prose="A statement.\n\n<!-- todo", declaration="theorem")

    codes = {code for code, _reason in _finding_map(blueprint)["roadmap/chapter/result.md"]}

    assert codes == {"missing-depends-section"}


def test_audit_does_not_read_a_comment_begun_on_the_title_line_as_prose(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    path = _article(blueprint, "chapter/result.md", prose="", declaration="theorem")
    write_annotated(
        path,
        "---\ndeclaration: theorem\n---\n\n# Result <!-- TODO:\nwrite the statement -->\n\n"
        "## Depends on\n\nNone.\n",
    )

    codes = {code for code, _reason in _finding_map(blueprint)["roadmap/chapter/result.md"]}

    assert codes == {"missing-statement-text"}


def _statement_codes(tmp_path: Path, prose: str) -> set[str]:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    _article(blueprint, "chapter/result.md", prose=prose, declaration="theorem")
    return {code for code, _reason in _finding_map(blueprint).get("roadmap/chapter/result.md", [])}


@pytest.mark.parametrize(
    "prose",
    [
        "TODO",
        "TODO: state it",
        "##### Setting\n\nTODO",
        "Setting\n=======\n\nTODO",
        "> ### Setting\n> TODO",
        "```lean\ntheorem draft : True := trivial\n```\n\nTODO",
        "```mermaid\ngraph TD\n```\n\nTODO",
        "TODO: tighten the bound.\n\nFor every $n$, $n + 0 = n$.",
        "<!-- For every $n$, $n + 0 = n$. -->\nTBD",
        "Unknown: whether $P = NP$.",
    ],
)
def test_audit_reports_a_placeholder_statement(tmp_path: Path, prose: str) -> None:
    assert _statement_codes(tmp_path, prose) == {"placeholder-statement-text"}


@pytest.mark.parametrize(
    "prose",
    [
        "<span hidden>For every $n$, $n + 0 = n$.</span>",
        "---",
        "[ ](missing.md)",
        "![diagram](diagram.png)",
        "...",
        "Setting\n=======",
        "> ### Setting",
        "- ### Setting",
    ],
)
def test_audit_reports_a_statement_that_shows_a_reader_nothing(tmp_path: Path, prose: str) -> None:
    assert _statement_codes(tmp_path, prose) == {"empty-statement-text"}


@pytest.mark.parametrize(
    "prose",
    [
        "Pending Mathlib PR 1234, this is `Nat.add_zero`.",
        "TODO state it",
        "$$\nn + 0 = n\n$$",
        "`Nat.add_zero`",
        pytest.param("```x``` is inline code here.", id="inline-backticks-are-not-a-fence"),
        "<div>\n\n    For all n.\n\n</div>",
        "TODO-lists form a monoid.",
        "Unknown-variance case: the sample mean is normal.",
    ],
)
def test_audit_accepts_a_statement_that_says_something(tmp_path: Path, prose: str) -> None:
    assert _statement_codes(tmp_path, prose) == set()


def test_audit_reads_a_comment_opener_in_inline_code_as_the_site_does(tmp_path: Path) -> None:
    # The site prints the code span and the sentence, so the statement is not
    # a placeholder. Splitting the article still takes ``<!--`` for a comment,
    # a separate fault, and not one in the statement.
    assert "placeholder-statement-text" not in _statement_codes(tmp_path, "TODO `<!--` real statement here")


def test_a_statement_from_a_fence_that_never_closes_keeps_its_statement_finding(tmp_path: Path) -> None:
    assert _statement_codes(tmp_path, "```\nFor all n, P(n) holds.") == {"unclosed-code-fence"}
    assert _statement_codes(tmp_path, "```\nTODO") == {
        "placeholder-statement-text",
        "unclosed-code-fence",
    }


@pytest.mark.parametrize(
    ("frontmatter", "line"),
    [
        pytest.param("", 13, id="plain"),
        # The frontmatter is not published, so a `<!--` there cannot comment out the fence below it.
        pytest.param("# <!-- draft\n", 14, id="after-a-frontmatter-comment"),
    ],
)
def test_audit_reports_an_unclosed_code_fence(tmp_path: Path, frontmatter: str, line: int) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    path = _article(blueprint, "chapter/result.md", annotated=False, declaration="theorem")
    text = path.read_text(encoding="utf-8").replace("---\n", f"---\n{frontmatter}", 1)
    path.write_text(text + "\n```lean\n#check result\n", encoding="utf-8")

    assert _finding_map(blueprint)["roadmap/chapter/result.md"] == [
        ("unclosed-code-fence", f"code fence opened on line {line} never closes")
    ]


def test_audit_names_only_the_first_fence_that_never_closes(tmp_path: Path) -> None:
    # Read as text, the first unclosed fence lets the later ~~~ open a second one; only the first is named.
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    path = _article(blueprint, "chapter/result.md", annotated=False, declaration="theorem")
    text = path.read_text(encoding="utf-8")
    path.write_text(text + "\n```lean\n#check result\n\n~~~\n#check other\n", encoding="utf-8")

    assert _finding_map(blueprint)["roadmap/chapter/result.md"] == [
        ("unclosed-code-fence", "code fence opened on line 13 never closes")
    ]


def test_audit_reports_an_unclosed_code_fence_in_a_chapter_article(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    _article(blueprint, "chapter/result.md", declaration="theorem")
    readme = blueprint / "roadmap" / "chapter" / "README.md"
    readme.write_text("# Chapter\n\n```text\nsketch\n", encoding="utf-8")

    assert ("unclosed-code-fence", "code fence opened on line 3 never closes") in _finding_map(blueprint)[
        "roadmap/chapter/README.md"
    ]


def test_audit_graph_reads_each_article_once_and_survives_one_removed_after_loading(tmp_path: Path) -> None:
    """The fence check reads what the statement checks read, so an article gone meanwhile raises nothing."""
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    path = _article(blueprint, "chapter/result.md", prose="```\nnever closed", declaration="theorem")
    graph = load_graph(blueprint)
    path.unlink()

    result = audit_module.audit_graph(graph)

    assert "unclosed-code-fence" not in {finding.code for finding in result.findings}


def test_audit_accepts_a_closed_code_fence_after_a_frontmatter_comment(tmp_path: Path) -> None:
    # Read with the body, the frontmatter's `<!--` would close at the arrow and the closing fence would open a new one.
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    path = _article(blueprint, "chapter/result.md", declaration="theorem")
    text = path.read_text(encoding="utf-8").replace("---\n", "---\n# <!-- draft\n", 1)
    path.write_text(text + "\n```mermaid\ngraph TD\n  A --> B\n```\n", encoding="utf-8")

    codes = {finding.code for finding in audit_blueprint(blueprint).findings}

    assert "unclosed-code-fence" not in codes


def test_statement_findings_say_what_is_wrong_only_on_formalizable_articles(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    _article(blueprint, "chapter/README.md", prose="TODO")
    _article(blueprint, "chapter/none.md", prose="", declaration="theorem")
    _article(blueprint, "chapter/todo.md", prose="TODO", declaration="theorem")
    _article(blueprint, "chapter/rule.md", prose="---", declaration="theorem")

    findings = _finding_map(blueprint)

    assert "roadmap/chapter/README.md" not in findings
    assert findings["roadmap/chapter/none.md"] == [
        ("missing-statement-text", "formalizable article has no statement text outside its H2 sections")
    ]
    assert findings["roadmap/chapter/todo.md"] == [
        (
            "placeholder-statement-text",
            "formalizable article's statement is a placeholder, or opens with one used as a marker",
        )
    ]
    assert findings["roadmap/chapter/rule.md"] == [
        ("empty-statement-text", "formalizable article's statement has no prose with a letter or digit")
    ]


def _duplicate_warnings(blueprint: Path) -> dict[str, str]:
    return {
        warning.article_path: warning.message
        for warning in audit_blueprint(blueprint).warnings
        if warning.code == "duplicate-lean-target"
    }


def test_audit_warns_when_two_articles_take_credit_for_one_declaration(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    # Each pair spells one Lean name two ways: _root_. and «» quoting drop out.
    _article(blueprint, "a.md", declaration="theorem", statement="formalized", lean="Ns.foo Ns.helper")
    _article(blueprint, "b.md", declaration="theorem", statement="formalized", proof="formalized", lean="_root_.Ns.«foo»")
    _article(blueprint, "c.md", declaration="theorem", mathlib="true", mathlib_declaration="Nat.add_comm")
    _article(blueprint, "d.md", declaration="theorem", mathlib="true", mathlib_declaration="_root_.«Nat».add_comm")

    result = audit_blueprint(blueprint)

    tail = "so one declaration gets credit more than once; keep it first in only one article"
    assert _duplicate_warnings(blueprint) == {
        "roadmap/a.md": f"its first lean name, Ns.foo, is also first in roadmap/b.md, {tail}",
        "roadmap/b.md": f"its first lean name, _root_.Ns.«foo», is also first in roadmap/a.md, {tail}",
        "roadmap/c.md": f"its first mathlib_declaration name, Nat.add_comm, is also first in roadmap/d.md, {tail}",
        "roadmap/d.md": f"its first mathlib_declaration name, _root_.«Nat».add_comm, is also first in roadmap/c.md, {tail}",
    }
    # A warning never fails the audit.
    assert not {finding.code for finding in result.findings} & {"duplicate-lean-target"}
    assert [warning["code"] for warning in json.loads(result.to_json())["warnings"]] == ["duplicate-lean-target"] * 4


def test_audit_leaves_supporting_catalog_repeated_distinct_and_placeholder_names_alone(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    _coverage(blueprint)
    formalized = {"declaration": "theorem", "statement": "formalized"}
    # Names after the first support an article and may recur, even as another article's first name.
    _article(blueprint, "supporting/a.md", lean="P.a P.shared", **formalized)
    _article(blueprint, "supporting/b.md", lean="P.b P.shared P.a", **formalized)
    _article(blueprint, "supporting/c.md", declaration="theorem", mathlib="true", mathlib_declaration="Nat.c Nat.both")
    _article(blueprint, "supporting/d.md", declaration="theorem", mathlib="true", mathlib_declaration="Nat.d Nat.both")
    # Progress counts only targets: no module catalog, container or leaf without a declaration.
    _article(blueprint, "catalog/inventory.md", catalog="module", lean="P.listed", statement="formalized")
    _article(blueprint, "catalog/article.md", lean="P.listed", **formalized)
    _article(blueprint, "chapter/README.md", lean="P.chapter", **formalized)
    _article(blueprint, "chapter/leaf.md", lean="P.chapter", **formalized)
    _article(blueprint, "undeclared/a.md", statement="formalized", lean="P.undeclared")
    _article(blueprint, "undeclared/b.md", lean="P.undeclared", **formalized)
    # One article repeating its own name.
    _article(blueprint, "repeated/a.md", lean="P.again P.again", **formalized)
    # Distinct names, including a quoted component that holds a dot.
    _article(blueprint, "distinct/a.md", lean="P.x.y", **formalized)
    _article(blueprint, "distinct/b.md", lean="P.«x.y»", **formalized)
    # A migration keeps the old article as a retracted or planned placeholder naming the same declaration.
    _article(blueprint, "migration/new.md", lean="P.moved", **formalized)
    _article(blueprint, "migration/retracted.md", declaration="theorem", statement="retracted", lean="P.moved")
    _article(blueprint, "migration/planned.md", declaration="theorem", lean="P.moved")
    _article(blueprint, "migration/upstream.md", declaration="theorem", mathlib="true", mathlib_declaration="Nat.moved")
    _article(blueprint, "migration/unasserted.md", declaration="theorem", mathlib_declaration="Nat.moved")
    # Lean credit and Mathlib credit are separate domains.
    _article(blueprint, "domains/local.md", lean="Nat.both", **formalized)
    _article(blueprint, "domains/upstream.md", declaration="theorem", mathlib="true", mathlib_declaration="Nat.both")

    assert "invalid-graph" not in {finding.code for finding in audit_blueprint(blueprint).findings}
    assert _duplicate_warnings(blueprint) == {}


def test_bundled_example_has_no_statement_or_fence_finding_and_credits_each_declaration_once(repo_root: Path) -> None:
    blueprint = repo_root / "tests" / "fixtures" / "cabannes-thesis-project" / "blueprint"

    codes = {finding.code for finding in audit_blueprint(blueprint).findings}

    assert not codes & {
        "missing-statement-text",
        "empty-statement-text",
        "placeholder-statement-text",
        "unclosed-code-fence",
    }
    assert _duplicate_warnings(blueprint) == {}
