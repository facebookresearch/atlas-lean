"""Deterministically audit a Markdown-native Autoform roadmap.

The audit is deliberately local and read-only. It derives its answer from the
blueprint Markdown and, when supplied, a local Lean source tree. It never
contacts a network service or writes generated state back into the blueprint.
"""

from __future__ import annotations

import json
import os
import re
import stat
import statistics
from bisect import bisect_right
from dataclasses import asdict, dataclass
from pathlib import Path

from . import map_levels
from . import status
from ._fs import directory_path as _directory_path
from ._fs import file_or_unexaminable
from .coverage import CoverageSummary, load_coverage, validate_coverage_roles
from .elaboration_limits import LimitSetting, limits_by_line, limits_in_force
from .graph import (
    IMPLEMENTATION_NOTES_DIR,
    Graph,
    GraphValidationError,
    Node,
    _countable,
    atlas_omissions,
    catalogs_without_ledger,
    load_graph,
    pinned_list_omissions,
)
from .lean import (
    _DECLARATION,
    _WANTED_KEYWORDS,
    Declaration,
    LeanSourceError,
    SourceIndex,
    _name_prefix,
    _unquoted_parts,
    _without_lean_comments,
    declaration_names,
    index_failure_message,
    resolve_lean_root,
    snapshot_project_sources,
)
from .markdown import article_parts as _article_parts
from .markdown import content_lines as _content_lines
from .markdown import first_unclosed_fence as _first_unclosed_fence
from .markdown import frontmatter_end as _frontmatter_end
from .markdown import has_substance as _has_substance
from .markdown import HEADING as _HEADING
from .markdown import _is_hidden_path
from .markdown import is_placeholder as _is_placeholder
from .markdown import local_target_issue as _local_target_issue
from .markdown import markdown_links as _markdown_links
from .markdown import visible_prose as _visible_prose
from .site_reading import coverage_warnings as _coverage_site_reading

#: More siblings than this at one level is a table of contents, not a chapter.
_MAX_DIRECT_CHILDREN = 24
#: A repository-wide subject index is itself a table of contents and can be
#: wider than a readable mathematical chapter while remaining navigable.
_MAX_ROOT_CHILDREN = 64
#: A module page lists one Lean module's declarations, so its width is the
#: module's: up to 120, the number the explorer's map was sized for.
_MAX_MODULE_CHILDREN = 120

#: A node is warned about as oversized only once its finished Lean work clears both
#: an absolute floor and a large multiple of this project's own median. The
#: multiple self-calibrates -- a project whose nodes are routinely long is
#: measured against itself, and a project with too few finished nodes to have a
#: meaningful median cannot clear the multiple at all. Every measurement is in
#: the warning's message, so ``--json`` over a finished project is the
#: calibration corpus for the threshold. Nothing authored in an article
#: predicts size: on the 43 finished nodes of phulin/finite-flat, prose length
#: correlates with realized Lean length at r = -0.03 and prerequisite count at
#: r = 0.25, and its largest node is 1344 lines of Lean behind 66 words of
#: prose, so pre-formalization size estimates were rejected.
_NODE_SIZE_FLOOR = 200
_NODE_SIZE_MULTIPLE = 4

#: A structure field is a projection Lean defines, a theorem when the field is
#: a proposition and a definition otherwise, and the index cannot tell which.
_THEOREM_KEYWORDS = frozenset({"lemma", "theorem", "theorem_wanted", "proof_wanted", "field"})
_DEF_KEYWORDS = frozenset({"def", "def_wanted", "irreducible_def", "field"})

_DECLARATION_KEYWORDS = {
    "abbrev": frozenset({"abbrev"}),
    "axiom": frozenset({"axiom"}),
    "class": frozenset({"class"}),
    "corollary": _THEOREM_KEYWORDS,
    "def": _DEF_KEYWORDS,
    "definition": _DEF_KEYWORDS,
    "inductive": frozenset({"inductive"}),
    "instance": frozenset({"instance", "instance_wanted"}),
    "irreducible_def": frozenset({"irreducible_def"}),
    "lemma": _THEOREM_KEYWORDS,
    "opaque": frozenset({"opaque"}),
    "proposition": _THEOREM_KEYWORDS,
    "structure": frozenset({"structure"}),
    "theorem": _THEOREM_KEYWORDS,
}

#: One ``@[...]`` attribute list; a string literal inside it may hold brackets.
_ATTRIBUTE_LIST = r'@\[(?:[^\]"]|"(?:[^"\\]|\\.)*")*\]'
#: The attribute lists and modifiers a declaration keyword closes, starting at
#: a line start, so contiguous attribute lines above the keyword's line count.
_DECLARATION_HEADER = re.compile(
    rf"(?:\A|\n)[ \t]*((?:{_ATTRIBUTE_LIST}\s*)*)"
    r"(?:(?:public|private|protected|noncomputable|partial|unsafe|scoped|local)\s+)*\Z"
)
_STRING_LITERAL = re.compile(r'"(?:[^"\\]|\\.)*"')
_DEPRECATED_ATTRIBUTE = re.compile(r"(?:\[|,)\s*(?:(?:scoped|local)\s+)?deprecated\b")
_IMPLEMENTATION_NOTE_ISSUE_MARKERS = (
    ": noncanonical implementation notes directory",
    ": implementation notes directory",
    ": implementation notes path",
    ": cannot read directory",
    ": implementation note must",
    ": implementation note names",
    ": cannot read implementation note",
    ": empty implementation note",
)


@dataclass(frozen=True, order=True, slots=True)
class AuditFinding:
    """One actionable roadmap problem at a stable blueprint-relative path."""

    article_path: str
    code: str
    reason: str


@dataclass(frozen=True, order=True, slots=True)
class DeclarationLimit:
    """One elaboration-limit setting a catalogued declaration is elaborated under."""

    name: str
    option: str
    value: int
    #: The ``set_option``'s ``path:line``, relative to the Lean root.
    location: str
    scope: str


@dataclass(frozen=True, order=True, slots=True)
class AuditWarning:
    """Information about an article that the audit reports but never fails on."""

    article_path: str
    code: str
    message: str
    declarations: tuple[DeclarationLimit, ...]


@dataclass(frozen=True, slots=True)
class AuditResult:
    """The complete, canonically ordered result of one audit."""

    findings: tuple[AuditFinding, ...] = ()
    coverage: CoverageSummary | None = None
    warnings: tuple[AuditWarning, ...] = ()

    @property
    def clean(self) -> bool:
        """Whether the audit found no roadmap problems; warnings do not count."""

        return not self.findings

    def as_dict(self) -> dict[str, object]:
        """Return a stable, machine-readable representation without host paths."""

        return {
            "clean": self.clean,
            "coverage": self.coverage.as_dict() if self.coverage is not None else None,
            "findings": [asdict(finding) for finding in self.findings],
            "warnings": [
                {**asdict(warning), "declarations": [asdict(entry) for entry in warning.declarations]}
                for warning in self.warnings
            ],
        }

    def to_json(self) -> str:
        """Serialize the result canonically for snapshots and automation."""

        return json.dumps(self.as_dict(), sort_keys=True, separators=(",", ":"))


def audit_blueprint(
    blueprint_dir: str | Path,
    *,
    lean_root: str | Path | None = None,
) -> AuditResult:
    """Audit *blueprint_dir* using only local, committed-style source files.

    Graph syntax errors are returned as structured findings rather than raised.
    Semantic checks run only after :func:`load_graph` has produced a valid graph.
    """

    given = Path(blueprint_dir).expanduser()
    resolved = _directory_path(given)
    blueprint = resolved or given.absolute()
    try:
        graph = load_graph(blueprint)
    except GraphValidationError as error:
        graph, invalid = None, error.issues
    # The graph names the folders render leaves out, which coverage may not link into.
    if resolved is not None and blueprint.is_dir():
        unpublished = graph.unpublished if graph else ()
        coverage, coverage_findings, coverage_warnings = _coverage_findings(blueprint, unpublished)
    else:
        coverage, coverage_findings, coverage_warnings = None, [], []
    if graph is None:
        findings = [
            AuditFinding(
                _validation_article_path(blueprint, issue),
                "invalid-graph",
                _stable_validation_reason(blueprint, issue),
            )
            for issue in invalid
        ]
        return _result([*findings, *coverage_findings], coverage=coverage, warnings=coverage_warnings)
    return audit_graph(
        graph,
        lean_root=lean_root,
        coverage=coverage,
        coverage_findings=coverage_findings,
        coverage_warnings=coverage_warnings,
    )


def audit_graph(
    graph: Graph,
    *,
    lean_root: str | Path | None = None,
    coverage: CoverageSummary | None = None,
    coverage_findings: list[AuditFinding] | None = None,
    coverage_warnings: list[AuditWarning] | None = None,
) -> AuditResult:
    """Audit an already loaded graph without modifying it or its source files."""

    findings: list[AuditFinding] = []
    warnings: list[AuditWarning] = []
    derived = status.derive(graph)
    contained: dict[str, list[str]] = {}
    for node in graph.nodes.values():
        if node.parent is not None:
            contained.setdefault(node.parent, []).append(node.id)

    scope_has_formalizable: dict[str, bool] = {}
    scope_fully_implemented: dict[str, bool] = {}
    for node_id in sorted(
        graph.nodes, key=lambda candidate: graph.nodes[candidate].depth, reverse=True
    ):
        has_formalizable = False
        fully_implemented = True
        for child_id in contained.get(node_id, ()):
            child = graph.nodes[child_id]
            # As on the site, a leaf marked not ready is a target too, so its scope stays open until it
            # is proved, and a module catalog never is.
            if child.catalog is None and (child.formalizable or (child.not_ready and child_id not in contained)):
                has_formalizable = True
                fully_implemented = fully_implemented and derived[child_id].proved
            if scope_has_formalizable[child_id]:
                has_formalizable = True
                fully_implemented = (
                    fully_implemented and scope_fully_implemented[child_id]
                )
        scope_has_formalizable[node_id] = has_formalizable
        scope_fully_implemented[node_id] = fully_implemented

    # Behind a linked notes folder a note lies outside the vault, so none is reported for deletion.
    notes = graph.blueprint_dir / IMPLEMENTATION_NOTES_DIR
    names = set() if notes.is_symlink() else _note_names(notes)
    for node_id in sorted(graph.nodes):
        node = graph.nodes[node_id]
        article_path = _relative_path(node.path, graph.blueprint_dir)
        children = contained.get(node_id, ())
        article = _read_article(node.path)

        implementation_done = derived[node_id].proved or (
            scope_has_formalizable[node_id] and scope_fully_implemented[node_id]
        )
        if implementation_done:
            # Named by its node id, or by its article_id until 0.9.0.
            for name in (node_id, node.article_id):
                if name in names:
                    findings.append(
                        AuditFinding(
                            article_path,
                            "stale-implementation-note",
                            "completed implementation scope still has "
                            f"{IMPLEMENTATION_NOTES_DIR}/{name}.md; delete it",
                        )
                    )

        if article.unclosed_fence is not None:
            findings.append(
                AuditFinding(
                    article_path,
                    "unclosed-code-fence",
                    f"code fence opened on line {article.unclosed_fence} never closes",
                )
            )

        if node.formalizable:
            if children:
                findings.append(
                    AuditFinding(
                        article_path,
                        "formalizable-container",
                        "formalizable article has contained articles; declaration-sized articles must be leaves",
                    )
                )
            statement_finding = _statement_finding(article.statement)
            if statement_finding is not None:
                findings.append(AuditFinding(article_path, *statement_finding))
            if not article.has_depends_section:
                findings.append(
                    AuditFinding(
                        article_path,
                        "missing-depends-section",
                        "formalizable article has no explicit '## Depends on' section",
                    )
                )
            if node.origin == "cited" and not node.sources:
                findings.append(
                    AuditFinding(
                        article_path,
                        "missing-source-link",
                        "cited formalizable article has no link under '## Sources'",
                    )
                )

        if node.catalog and children:
            findings.append(
                AuditFinding(
                    article_path,
                    "catalog-container",
                    "catalog article has contained articles; a module catalog must be a leaf",
                )
            )

        repository_subject_index = (
            node.id == "roadmap"
            and node.parent is None
            and bool(children)
            and all(graph.nodes[child].path.name == "README.md" for child in children)
        )
        if repository_subject_index:
            child_limit = _MAX_ROOT_CHILDREN
        elif node.navigation == "module":
            child_limit = _MAX_MODULE_CHILDREN
        else:
            child_limit = _MAX_DIRECT_CHILDREN
        if len(children) > child_limit:
            findings.append(
                AuditFinding(
                    article_path,
                    "overfull-container",
                    f"article directly contains {len(children)} articles, more than the "
                    f"{child_limit}-article limit; group them into chapters",
                )
            )

        if node.mathlib and not declaration_names(node.mathlib_declaration or ""):
            findings.append(
                AuditFinding(
                    article_path,
                    "mathlib-without-declaration",
                    "mathlib is true but mathlib_declaration metadata is missing",
                )
            )

        formalization_evidence = (
            bool(node.lean)
            or node.statement_formalized
            or node.proof_formalized
            or node.mathlib
            or bool(node.mathlib_declaration)
            or bool(node.mathlib_file)
            or derived[node_id].proved
        )
        if not children and formalization_evidence and not (node.declaration or node.catalog):
            findings.append(
                AuditFinding(
                    article_path,
                    "missing-declaration-intent",
                    "formalization-bearing leaf has no declaration intent metadata",
                )
            )

        findings.extend(_source_findings(graph, node, article_path, warnings))

    findings.extend(
        AuditFinding(
            _relative_path(graph.nodes[node_id].path, graph.blueprint_dir),
            "catalog-missing-ledger",
            "module catalog links no declaration ledger under blueprint/sources/ from '## Sources'",
        )
        for node_id in catalogs_without_ledger(graph)
    )
    if coverage_findings is None:
        coverage, coverage_findings, coverage_warnings = _coverage_findings(graph.blueprint_dir, graph.unpublished)
    findings.extend(coverage_findings)
    warnings.extend(coverage_warnings or ())
    warnings.extend(AuditWarning("atlas.json", "atlas-omission", omission, ()) for omission in atlas_omissions(graph))
    warnings.extend(
        AuditWarning(subject, "invalid-pinned-list", omission, ()) for subject, omission in pinned_list_omissions(graph)
    )
    # The loader's note warnings, at the note or folder each names.
    warnings.extend(
        AuditWarning(path, "invalid-implementation-note", _stable_validation_reason(graph.blueprint_dir, warning), ())
        for warning in graph.warnings
        if (path := _implementation_note_path(warning)) is not None
    )
    # The headings the site reads otherwise than autoform (#598), as check words them, less the node id it leads
    # with. Only render reads a page as the site publishes it, which audit may not import (test_ui_boundary), so
    # audit warns on a page the site shows as typed too, where check does not.
    warnings.extend(
        AuditWarning(
            _relative_path(node.path, graph.blueprint_dir),
            "site-heading",
            warning.removeprefix(f"{node.id}: "),
            (),
        )
        for node in graph.nodes.values()
        if not any(node.path.is_relative_to(folder) for folder in graph.unpublished)
        for warning in node.site_heading_warnings
    )
    # The coverage links reading as the site does would judge otherwise from 0.9.0; check warns about articles' links.
    warnings.extend(
        AuditWarning(_relative_path(path, graph.blueprint_dir), "site-reading", warning, ())
        for path, warning in _coverage_site_reading(graph.blueprint_dir, graph.unpublished)
    )
    warnings.extend(_duplicate_target_warnings(graph))
    warnings.extend(_map_overwide_warnings(graph))
    for issue in () if coverage is None else validate_coverage_roles(graph, coverage):
        reason = f"{issue.reason}{f' (line {issue.line})' if issue.line else ''}"
        if issue.code == "decomposed-without-declaration":
            warnings.append(AuditWarning("coverage/README.md", issue.code, reason, ()))
        else:
            findings.append(AuditFinding("coverage/README.md", issue.code, reason))
    if lean_root is not None:
        findings.extend(_lean_findings(graph, lean_root, warnings=warnings))
    return _result(findings, coverage=coverage, warnings=warnings)


@dataclass(frozen=True, slots=True)
class _ArticleShape:
    statement: str
    has_depends_section: bool
    #: The one-based source line of the first fence that never closes.
    unclosed_fence: int | None = None


def _note_names(notes: Path) -> set[str]:
    """The name of each note in ``notes``, its path without ``.md``, as it is
    spelled: a regular file outside hidden folders and folder links, which
    could lead out of the vault. None is read where a folder cannot be."""

    names = set()
    for directory, folders, files in os.walk(notes):
        folders[:] = [folder for folder in folders if not folder.startswith(".")]
        for file in files:
            path = Path(directory, file)
            try:
                regular = stat.S_ISREG(path.lstat().st_mode)
            except OSError:
                continue
            if regular and file.endswith(".md") and not file.startswith("."):
                names.add(path.relative_to(notes).as_posix().removesuffix(".md"))
    return names


def _read_article(path: Path) -> _ArticleShape:
    try:
        text = path.read_text(encoding="utf-8")
    except (OSError, UnicodeError):
        return _ArticleShape(statement="", has_depends_section=False)

    parts = _article_parts(text)
    lines = text.splitlines()
    start = _frontmatter_end(lines)
    unclosed = _first_unclosed_fence(lines[start:])
    return _ArticleShape(
        statement=parts.statement,
        has_depends_section=any(section.title.casefold() == "depends on" for section in parts.sections),
        unclosed_fence=None if unclosed is None else start + unclosed + 1,
    )


def _statement_finding(statement: str) -> tuple[str, str] | None:
    """Return the code and reason for what is wrong with a statement's text, if anything.

    The text is judged as the site publishes it, so a hidden element, an image
    or a bare rule states nothing however much source it takes.
    """

    prose = _visible_prose(statement)
    if not _has_substance(prose):
        # A subheading names what follows; alone it states nothing.
        if not any(line.strip() and not _HEADING.match(line) for line in _content_lines(statement)):
            return "missing-statement-text", "formalizable article has no statement text outside its H2 sections"
        return "empty-statement-text", "formalizable article's statement has no prose with a letter or digit"
    if _is_placeholder(prose):
        return (
            "placeholder-statement-text",
            "formalizable article's statement is a placeholder, or opens with one used as a marker",
        )
    return None


def _source_findings(graph: Graph, node: Node, article_path: str, warnings: list[AuditWarning]) -> list[AuditFinding]:
    findings: list[AuditFinding] = []
    for target in (*node.sources, *node.wrapped_sources):
        issue = _local_target_issue(node.path, target, graph.blueprint_dir, label="source")
        if issue is not None:
            code, reason = issue
            # Audit did not read a wrapped link before, so it warns (#325).
            if target in node.wrapped_sources:
                warnings.append(AuditWarning(article_path, code, reason, ()))
            else:
                findings.append(AuditFinding(article_path, code, reason))
    return findings


def _coverage_findings(
    blueprint: Path, unpublished: tuple[Path, ...]
) -> tuple[CoverageSummary | None, list[AuditFinding], list[AuditWarning]]:
    coverage_root = blueprint / "coverage"
    contract = coverage_root / "README.md"
    coverage, issues = load_coverage(blueprint, unpublished=unpublished)
    findings = [
        AuditFinding(
            "coverage/README.md",
            (
                "missing-coverage-contract"
                if issue.reason == "coverage contract is missing"
                else "invalid-coverage-contract"
            ),
            f"{issue.reason}{f' (line {issue.line})' if issue.line else ''}",
        )
        for issue in issues
    ]

    if coverage is not None:
        for entry in coverage.entries:
            if entry.disposition == "MAPPED":
                findings.append(
                    AuditFinding(
                        "coverage/README.md",
                        "declared-coverage-gap",
                        f"coverage area {entry.area!r} is mapped but not dispositioned (line {entry.line})",
                    )
                )

    warnings: list[AuditWarning] = []
    # Render omits hidden files, so their links are never published.
    coverage_files = sorted(
        path
        for path in coverage_root.rglob("*.md")
        if file_or_unexaminable(path) and not _is_hidden_path(path, blueprint)
    )
    for path in coverage_files:
        article_path = _relative_path(path, blueprint)
        try:
            text = path.read_text(encoding="utf-8")
        except (OSError, UnicodeError):
            # load_coverage already gives the canonical contract its more precise
            # invalid-coverage-contract diagnostic.
            if path != contract:
                findings.append(
                    AuditFinding(
                        article_path,
                        "unreadable-coverage-file",
                        "coverage file cannot be read as UTF-8",
                    )
                )
            continue

        for line_number, _, target, wrapped in _markdown_links(text):
            issue = _local_target_issue(path, target, blueprint, label="coverage", unpublished=unpublished)
            if issue is not None:
                code, reason = issue
                reason = f"{reason} (line {line_number})"
                # Audit did not read a wrapped link before, so it warns (#325).
                if wrapped:
                    warnings.append(AuditWarning(article_path, code, reason, ()))
                else:
                    findings.append(AuditFinding(article_path, code, reason))
    return coverage, findings, warnings


def _lean_findings(
    graph: Graph,
    lean_root: str | Path,
    *,
    warnings: list[AuditWarning] | None = None,
) -> list[AuditFinding]:
    """Check every article's Lean targets, adding their warnings to *warnings* if given."""

    try:
        root = resolve_lean_root(lean_root)
    except LeanSourceError as error:
        return [AuditFinding(".", "invalid-lean-root", str(error))]

    findings: list[AuditFinding] = []
    try:
        snapshot = snapshot_project_sources(root)
    except OSError as error:
        return [
            AuditFinding(
                ".",
                "unreadable-lean-sources",
                index_failure_message(error),
            )
        ]
    index = snapshot.index
    spans = _source_spans(index)
    sizes: dict[str, int] = {}
    sources = _SourceLines(snapshot.source_files)
    catalogs: dict[str, tuple[Declaration, ...]] = {}
    wanted_statements: list[AuditWarning] = []
    for node_id in sorted(graph.nodes):
        node = graph.nodes[node_id]
        article_path = _relative_path(node.path, graph.blueprint_dir)
        names = declaration_names(node.lean or "")
        resolved = []
        for name in names:
            if ambiguous := index.ambiguity(name):
                findings.append(
                    AuditFinding(
                        article_path,
                        "lean-target-ambiguous",
                        f"Lean declaration target is defined more than once: {name} ({ambiguous})",
                    )
                )
            elif (declaration := index.find(name)) is None:
                reason = f"Lean declaration target was not found: {name}"
                if node.catalog:
                    # The index records only names written after a declaration keyword.
                    reason += "; a name Lean generates is not indexed and belongs in the catalog's ledger"
                findings.append(AuditFinding(article_path, "lean-target-not-found", reason))
            else:
                resolved.append(declaration)

        kinds = [_kind(declaration, index) for declaration in resolved]
        expected = _DECLARATION_KEYWORDS.get(status.declaration_command(node.declaration).casefold())

        # A wanted target states its result and nothing more. Without a body it
        # elaborates to a placeholder without sorry, so no sorry check catches it.
        # A catalog recording proof: formalized counts as proved too, so this
        # check runs before catalogs leave the loop below. A Mathlib article
        # counts as proved whatever it records, and CI's kernel-trust audit
        # refuses a placeholder behind one.
        if node.proof_formalized:
            claim = "proof: formalized"
        elif node.statement_formalized and status.is_definition(node):
            claim = "statement: formalized, which proves a definition"
        elif node.mathlib:
            claim = "mathlib: true"
        else:
            claim = None
        if claim is not None:
            for declaration, kind in zip(resolved, kinds):
                if kind in _WANTED_KEYWORDS:
                    what = f"an alias of a {kind}" if declaration.alias else f"a {kind}"
                    findings.append(
                        AuditFinding(
                            article_path,
                            "lean-target-wanted",
                            f"lean target {declaration.name} is {what}, which defers "
                            f"its proof or construction, so it cannot back {claim}",
                        )
                    )
        elif graph.open_statements and node.statement_formalized and expected == _THEOREM_KEYWORDS:
            # Under the open policy a dependent's proof may cite a theorem once it is stated, but not a wanted
            # placeholder, so one behind an open statement warns (#325). Under the strict policy it waits for the proof.
            for declaration, kind in zip(resolved, kinds):
                if kind in {"theorem_wanted", "proof_wanted"}:
                    what = f"an alias of a {kind}" if declaration.alias else f"a {kind}"
                    wanted_statements.append(
                        AuditWarning(
                            article_path,
                            "lean-target-wanted",
                            f"lean target {declaration.name} is {what}, which no dependent can cite; "
                            "state the theorem with a sorry proof instead",
                            (),
                        )
                    )

        # Catalog declarations were resolved above like every other Lean target,
        # and the wanted finding applies to them. A catalog inventories code
        # that already exists, so its limits are only warnings, read like a
        # declaration article's from what each alias reaches, and the
        # deprecation, kind and size checks below apply only to declaration
        # articles.
        if node.catalog is not None:
            catalogs[article_path] = tuple(
                dict.fromkeys(index.reached(declaration) or declaration for declaration in resolved)
            )
            continue

        for declaration in resolved:
            if _declared_deprecated(declaration, sources):
                findings.append(
                    AuditFinding(
                        article_path,
                        "lean-target-deprecated",
                        f"lean target {declaration.name} is deprecated; point lean: at its replacement",
                    )
                )

        # An alias's proof is its target's, so the limits and size are the
        # target's too. An alias whose target the index cannot place is
        # measured like any other declaration.
        bodies = list(dict.fromkeys(index.reached(declaration) or declaration for declaration in resolved))
        for body in bodies:
            findings.extend(_limit_findings(article_path, body, sources, _limit_line(body, index)))

        # An alias whose target the index cannot place may have any kind.
        if expected and resolved and not any(kind is None or kind in expected for kind in kinds):
            described = {
                f"alias of {kind}" if declaration.alias else str(kind) for declaration, kind in zip(resolved, kinds)
            }
            actual = ", ".join(sorted(described))
            findings.append(
                AuditFinding(
                    article_path,
                    "lean-target-kind-mismatch",
                    f"Lean target kind {actual} does not match declaration intent {node.declaration}",
                )
            )

        if resolved:
            sizes[node_id] = sum(spans[body] for body in bodies)

    if warnings is not None:
        warnings.extend(wanted_statements)
        warnings.extend(_size_warnings(graph, sizes))
        warnings.extend(_catalog_limit_warnings(catalogs, sources, index))
    return findings


def _kind(declaration: Declaration, index: SourceIndex) -> str | None:
    """The keyword whose kind ``declaration`` has; an alias has its target's.

    Each name of ``alias ⟨mp, mpr⟩`` is a theorem whatever its target is, and
    so is an alias of one. Any other alias whose target the index cannot place
    has no known kind: ``None``.
    """

    while declaration.alias is not None:
        if declaration.alias.iff:
            return "theorem"
        target = index.alias_target(declaration)
        if target is None:
            return None
        declaration = target
    return declaration.keyword


class _SourceLines:
    """The captured source generation's lines without comments, for lexical checks.

    A file is decoded and stripped the first time a check asks for it: the
    checks read only the files holding an article's targets, so the rest of a
    large Lean root is never stripped.
    """

    def __init__(self, source_files: tuple[tuple[Path, bytes], ...]) -> None:
        self._data = dict(source_files)
        self._lines: dict[Path, list[str] | None] = {}

    def get(self, path: Path) -> list[str] | None:
        """The file's lines, or ``None`` when it was not captured or is not UTF-8."""

        if path not in self._lines:
            data = self._data.get(path)
            try:
                self._lines[path] = None if data is None else _without_lean_comments(data.decode("utf-8")).splitlines()
            except UnicodeError:
                self._lines[path] = None
        return self._lines[path]


def _declared_deprecated(declaration: Declaration, sources: _SourceLines) -> bool:
    """Whether the source declaration carries the ``deprecated`` attribute lexically.

    Only ``@[...]`` lists before the keyword count: on the declaration's line,
    or on the contiguous attribute lines directly above it. Comments are
    blanked first, so a commented-out attribute does not count. A field takes
    none from its structure: Lean puts a structure's attributes on the
    structure alone, even when a field shares its line.
    """

    if declaration.keyword == "field":
        return False
    lines = sources.get(declaration.path)
    if lines is None or not 0 < declaration.line <= len(lines):
        return False
    line = lines[declaration.line - 1]
    keyword = _DECLARATION.match(line)
    if keyword is None:
        return False
    # The attribute lines cannot reach above the previous declaration, so the
    # search never rescans the whole file.
    first = declaration.line - 1
    while first and not _DECLARATION.match(lines[first - 1]):
        first -= 1
    header = _DECLARATION_HEADER.search("\n".join([*lines[first : declaration.line - 1], line[: keyword.start(1)]]))
    return header is not None and any(
        _DEPRECATED_ATTRIBUTE.search(_STRING_LITERAL.sub('""', attributes))
        for attributes in re.findall(_ATTRIBUTE_LIST, header.group(1))
    )


def _limit_line(declaration: Declaration, index: SourceIndex) -> int:
    """The line of the command that elaborates ``declaration``: a field's structure's, otherwise its own."""

    if declaration.keyword == "field":
        # The structure is the last declaration of its name above the field in
        # the field's own file, even where the name is declared elsewhere too.
        above = [
            item.line
            for item in index.occurrences(_name_prefix(declaration.name))
            if item.keyword in ("structure", "class")
            and item.path == declaration.path
            and item.line <= declaration.line
        ]
        if above:
            return max(above)
    return declaration.line


def _limit_findings(
    article_path: str,
    declaration: Declaration,
    sources: _SourceLines,
    line: int,
) -> list[AuditFinding]:
    """Flag a target with no elaboration limit, or a raised one it only inherits.

    A raised limit put on the declaration itself is the accepted Mathlib
    practice and is not reported; one inherited from a file- or section-wide
    ``set_option`` also covers every neighbour, needed or not.
    """

    lines = sources.get(declaration.path)
    if lines is None:
        return []
    location = declaration.path.as_posix()
    findings: list[AuditFinding] = []
    for setting in limits_in_force(lines, line):
        option = f"set_option {setting.option} {setting.value}"
        problem = _limit_problem(setting)
        if problem == "unbounded":
            findings.append(
                AuditFinding(
                    article_path,
                    "lean-target-unbounded-limit",
                    f"lean target {declaration.name} has no {setting.option} limit: "
                    f"`{option}` at {location}:{setting.line}; set a finite limit",
                )
            )
        elif problem == "unscoped":
            findings.append(
                AuditFinding(
                    article_path,
                    "lean-target-unscoped-limit",
                    f"lean target {declaration.name} inherits the {setting.scope}-wide "
                    f"`{option}` at {location}:{setting.line}; put "
                    f"`set_option {setting.option} N in` on the declarations that need it",
                )
            )
    return findings


def _limit_problem(setting: LimitSetting) -> str | None:
    """Classify a limit setting as ``unbounded``, ``unscoped``, or ``None`` when it is accepted.

    Declaration findings and catalog warnings share this one rule.
    """

    if setting.unbounded:
        return "unbounded"
    if setting.raised and setting.scope in {"file", "section"}:
        return "unscoped"
    return None


def _catalog_limit_warnings(
    catalogs: dict[str, tuple[Declaration, ...]],
    sources: _SourceLines,
    index: SourceIndex,
) -> list[AuditWarning]:
    """Aggregate what :func:`_limit_findings` reports into one warning per catalog and code.

    A catalog can name thousands of declarations, so each file is read once per
    indentation its catalogued declarations start at, not once per declaration.
    """

    lines = {declaration: _limit_line(declaration, index) for items in catalogs.values() for declaration in items}
    starts: dict[Path, set[int]] = {}
    for declaration, line in lines.items():
        starts.setdefault(declaration.path, set()).add(line)
    in_force = {path: limits_by_line(sources.get(path) or [], numbers) for path, numbers in starts.items()}
    warnings: list[AuditWarning] = []
    for article_path, declarations in catalogs.items():
        affected: dict[str, list[DeclarationLimit]] = {}
        for declaration in declarations:
            for setting in in_force[declaration.path].get(lines[declaration], ()):
                problem = _limit_problem(setting)
                if problem is None:
                    continue
                location = f"{declaration.path.as_posix()}:{setting.line}"
                affected.setdefault(problem, []).append(
                    DeclarationLimit(declaration.name, setting.option, setting.value, location, setting.scope)
                )
        noun = "declaration" if len(declarations) == 1 else "declarations"
        for problem, entries in affected.items():
            entries.sort(key=lambda entry: entry.name)
            count = len({entry.name for entry in entries})
            options = sorted({entry.option for entry in entries})
            example = f"{entries[0].name} at {entries[0].location}" + (f" and {count - 1} more" if count > 1 else "")
            # A catalog lists code that builds today, so the warning informs:
            # a guessed limit can stop a declaration from elaborating.
            if problem == "unbounded":
                verb = "has" if count == 1 else "have"
                summary = f"{verb} " + " or ".join(f"no {option} limit" for option in options)
                change = "a finite limit"
            else:
                verb = "inherits" if count == 1 else "inherit"
                summary = f"{verb} a file- or section-wide raised {' or '.join(options)} limit"
                wrappers = " or ".join(f"`set_option {option} N in`" for option in options)
                change = f"{wrappers} on the declarations that need it"
            message = (
                f"{count} of {len(declarations)} catalogued {noun} {summary} ({example}); "
                f"existing code: change it only on request, and {change} must pass a rebuild"
            )
            warnings.append(AuditWarning(article_path, f"catalog-{problem}-limit", message, tuple(entries)))
    return warnings


def _source_spans(index: SourceIndex) -> dict[Declaration, int]:
    """Measure each declaration's source span, up to the next declaration in its file.

    This is the retrospective size signal: unlike anything authored in the
    article, it is what the node actually cost once it was formalized.
    """

    declarations = {*index.declarations.values(), *(item for same in index.duplicates.values() for item in same)}
    starts: dict[Path, list[int]] = {}
    for declaration in declarations:
        # A field is a line of its structure, which it does not end.
        if declaration.keyword != "field":
            starts.setdefault(declaration.path, []).append(declaration.line)
    tails: dict[Path, int] = {}
    for path, lines in starts.items():
        lines.sort()
        tails[path] = index.line_counts.get(path, 0)

    spans: dict[Declaration, int] = {}
    for declaration in declarations:
        if declaration.keyword == "field":
            spans[declaration] = 1
            continue
        lines = starts[declaration.path]
        following = bisect_right(lines, declaration.line)
        end = lines[following] - 1 if following < len(lines) else tails[declaration.path]
        spans[declaration] = max(1, end - declaration.line + 1)
    return spans


def _map_overwide_warnings(graph: Graph) -> list[AuditWarning]:
    """Warn at each folder article with more parts directly below it than the project map shows at one level
    (``map-overwide``), counted from the folder articles as autoform_cli.map_levels counts them: the map shows those
    parts in generated groups, titled as pages of it, and render reports the level too. A folder in an unpublished
    folder is left out, as the site leaves it out."""

    folders = {
        node_id: node
        for node_id, node in graph.nodes.items()
        if node.path.name == "README.md" and not any(node.path.is_relative_to(folder) for folder in graph.unpublished)
    }
    wide = map_levels.overwide(
        {node_id: node.parent if node.parent in folders else None for node_id, node in folders.items()},
        {node_id: node.navigation for node_id, node in folders.items()},
    )
    return [
        AuditWarning(
            _relative_path(folders[node_id].path, graph.blueprint_dir),
            "map-overwide",
            f"{count} parts directly below it, more than the {map_levels.GROUP_LIMIT} the project map shows at one "
            "level, so the map shows them in groups titled as pages of it; nest some of them in new folders",
            (),
        )
        for node_id, count in sorted(wide.items())
    ]


def _duplicate_target_warnings(graph: Graph) -> list[AuditWarning]:
    """Warn at each target that takes credit for a declaration another target also takes.

    Progress counts targets, leaves that carry ``declaration:`` (never a module
    catalog). A target recording ``statement: formalized`` takes progress credit
    for its first ``lean:`` name, and a ``mathlib: true`` one Mathlib credit for
    its first ``mathlib_declaration`` name. Later names support it and may recur,
    and a target recording neither, such as a ``statement: retracted``
    placeholder during a migration, takes no credit.
    """

    claims: dict[tuple[str, tuple[str, ...]], list[tuple[str, str]]] = {}
    for node_id in _countable(graph):
        node = graph.nodes[node_id]
        owned = []
        if node.statement_formalized:
            owned.append(("lean", declaration_names(node.lean or "")[:1]))
        if node.mathlib:
            owned.append(("mathlib_declaration", declaration_names(node.mathlib_declaration or "")[:1]))
        for key, names in owned:
            for name in names:
                article_path = _relative_path(node.path, graph.blueprint_dir)
                claims.setdefault((key, _unquoted_parts(name)), []).append((article_path, name))
    warnings = []
    for (key, _), owners in claims.items():
        if len(owners) < 2:
            continue
        for article_path, name in owners:
            others = ", ".join(sorted(other for other, _ in owners if other != article_path))
            warnings.append(
                AuditWarning(
                    article_path,
                    "duplicate-lean-target",
                    f"its first {key} name, {name}, is also first in {others}, so one declaration "
                    "gets credit more than once; keep it first in only one article",
                    (),
                )
            )
    return warnings


def _size_warnings(graph: Graph, sizes: dict[str, int]) -> list[AuditWarning]:
    """Warn about nodes that are large outliers against this project's own work.

    The median moves whenever any article's Lean lands, so a node nobody edited
    can cross the limit; that is information about decomposition, not a
    problem the audit should fail on.
    """

    if not sizes:
        return []
    median = statistics.median(sizes.values())
    limit = max(_NODE_SIZE_FLOOR, _NODE_SIZE_MULTIPLE * median)
    return [
        AuditWarning(
            _relative_path(graph.nodes[node_id].path, graph.blueprint_dir),
            "node-too-large",
            f"node's Lean declarations span {size} lines against this project's "
            f"{median:g}-line median; split it into pull-request-sized nodes",
            (),
        )
        for node_id, size in sorted(sizes.items())
        if size >= limit
    ]


def _stable_validation_reason(blueprint: Path, issue: str) -> str:
    return issue.replace(str(blueprint), ".")


def _implementation_note_path(issue: str) -> str | None:
    """The note or notes folder a loader warning names, or None for a warning about anything else."""
    if issue.startswith("cannot inspect implementation notes: "):
        return "."  # the blueprint folder cannot be listed
    subject = issue.split(":", 1)[0].split("/")
    if IMPLEMENTATION_NOTES_DIR.casefold() in {part.casefold() for part in subject}:
        for marker in _IMPLEMENTATION_NOTE_ISSUE_MARKERS:
            boundary = issue.rfind(marker)
            if boundary >= 0:
                return issue[:boundary]
    return None


def _validation_article_path(blueprint: Path, issue: str) -> str:
    node_id = issue.split(":", 1)[0]
    if not node_id or " " in node_id:
        return "."

    roadmap = blueprint / "roadmap"
    if node_id == "roadmap":
        candidate = roadmap / "README.md"
    else:
        readme = roadmap / node_id / "README.md"
        # os.path.exists is False for a path it cannot stat; Path.exists raises before 3.14.
        candidate = readme if os.path.exists(readme) else roadmap / f"{node_id}.md"
        if node_id.casefold().endswith(".md") and not os.path.exists(candidate):
            candidate = roadmap / node_id  # discovery names a page it could not load by its file
    if roadmap.exists():
        return _relative_path(candidate, blueprint)
    return "."


def _relative_path(path: Path, root: Path) -> str:
    try:
        return path.resolve().relative_to(root.resolve()).as_posix()
    except ValueError:
        return "."


def _result(
    findings: list[AuditFinding],
    *,
    coverage: CoverageSummary | None = None,
    warnings: list[AuditWarning] | None = None,
) -> AuditResult:
    return AuditResult(tuple(sorted(set(findings))), coverage, tuple(sorted(warnings or ())))


__all__ = ["AuditFinding", "AuditResult", "AuditWarning", "DeclarationLimit", "audit_blueprint", "audit_graph"]
