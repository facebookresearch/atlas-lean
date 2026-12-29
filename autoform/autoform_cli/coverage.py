"""Parse the machine-checkable source coverage contract.

The contract is one Markdown table in ``coverage/README.md``. Because it is the
only place a project states what its roadmap is supposed to cover, every rule
here is written to fail closed: anything that does not visibly render, and any
evidence that says nothing, is rejected rather than quietly accepted.

The edge cases the CLI reference leaves out: a closing fence carries nothing
but its marker; a table, row or cell hidden by its own or an ancestor's
``hidden`` attribute is not published, and hiding is read from HTML, not CSS,
so a stylesheet class or inline ``display: none`` still counts as published; a
row whose removal would change the rest of the page is refused; a link missing
its closing parenthesis does not count; and fragments are checked against the
heading IDs Python-Markdown produces with the extensions a site's
``mkdocs.yml`` enables (``markdown.SITE_EXTENSIONS``).
"""

from __future__ import annotations

import hashlib
import json
import os
import re
from collections import Counter
from collections.abc import Mapping, Sequence
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import TYPE_CHECKING
from urllib.parse import unquote, urlsplit

from ._fs import resolved_path
from .markdown import (
    INLINE_CODE,
    Content,
    PublishedTable,
    blueprint_root,
    content,
    link_targets,
    local_target_issue,
    published_tables,
    rendered_visible_text,
)
from .markdown import has_substance as _has_substance
from .markdown import is_placeholder as _is_placeholder

if TYPE_CHECKING:
    from .graph import Graph

COVERAGE_SCHEMA = "autoform-coverage/v2"
COVERAGE_DISPOSITIONS = ("MAPPED", "DECOMPOSED", "INVENTORIED", "DEFERRED", "OUT")
_EXPECTED_HEADER = ("Area", "Coverage", "Evidence")
_SEPARATOR = re.compile(r"^:?-{3,}:?$")

#: Stem of the marker that stands in for a row's cells when tracing which
#: published table those source lines became. Grown by `_unique_marker` until
#: neither the source nor the rendered page can produce it, so provenance never
#: rests on a coincidence.
_ROW_MARKER = "autoformcoveragerowmarker"


@dataclass(frozen=True, order=True, slots=True)
class CoverageIssue:
    """One structural problem in a coverage contract."""

    line: int
    reason: str


@dataclass(frozen=True, order=True, slots=True)
class CoverageRoleIssue:
    """One graph-semantic mismatch in an otherwise valid coverage contract."""

    line: int
    code: str
    reason: str


@dataclass(frozen=True, slots=True)
class CoverageEntry:
    """One source area and its explicit roadmap disposition."""

    area: str
    disposition: str
    evidence: str
    line: int

    def as_dict(self) -> dict[str, int | str]:
        return asdict(self)


@dataclass(frozen=True, slots=True)
class CoverageSummary:
    """Canonical coverage rows, counts, and source binding.

    The summary describes what the author *declared*. It is deliberately not a
    measurement of the source tree: nothing here reads the Lean project or
    counts proved declarations.
    """

    schema: str
    source_path: str
    source_sha256: str
    entries: tuple[CoverageEntry, ...]

    @property
    def counts(self) -> dict[str, int]:
        totals = Counter(entry.disposition for entry in self.entries)
        return {disposition: totals[disposition] for disposition in COVERAGE_DISPOSITIONS}

    @property
    def complete(self) -> bool:
        """Whether every author-declared row reached a terminal disposition.

        Terminal means the row is no longer ``MAPPED`` -- the author has either
        decomposed it into declaration-sized mathematical articles, inventoried
        it in module catalogs, deferred it to a named milestone, or excluded it
        with a reason.

        This is a claim about the *contract*, not about the project. It does not
        establish that the declared rows cover the source exhaustively, and it
        says nothing about whether the linked roadmap articles are formalized or
        proved. A project that declares one narrow area and disposes of it
        reports ``complete`` while most of its source remains undeclared.
        """

        return bool(self.entries) and not self.counts["MAPPED"]

    def as_dict(self) -> dict[str, object]:
        return {
            "complete": self.complete,
            "counts": self.counts,
            "entries": [entry.as_dict() for entry in self.entries],
            "schema": self.schema,
            "source_path": self.source_path,
            "source_sha256": self.source_sha256,
        }

    def to_json(self) -> str:
        return json.dumps(self.as_dict(), sort_keys=True, separators=(",", ":"))


def load_coverage(
    blueprint_dir: str | Path,
    *,
    unpublished: tuple[Path, ...] = (),
    accepted: Mapping[Path, frozenset[str] | None] | None = None,
) -> tuple[CoverageSummary | None, tuple[CoverageIssue, ...]]:
    """Read and validate ``coverage/README.md`` without modifying it; it may not link into *unpublished* folders.

    A link to an *accepted* file, which render leaves out but publishes the link's text for, counts as
    resolved, though not with a fragment that names none of the anchors it maps the file to."""

    blueprint = blueprint_root(blueprint_dir)
    path = blueprint / "coverage" / "README.md"
    try:
        content = path.read_bytes()
        text = content.decode("utf-8")
    except FileNotFoundError:
        return None, (CoverageIssue(0, "coverage contract is missing"),)
    except UnicodeError:
        return None, (CoverageIssue(0, "coverage contract cannot be read as UTF-8"),)
    except OSError:
        return None, (CoverageIssue(0, "coverage contract cannot be read"),)

    rows, issues = _parse_table(text)
    issues.extend(
        _validate_evidence(rows, blueprint=blueprint, coverage_path=path, unpublished=unpublished, accepted=accepted)
    )
    if issues:
        return None, tuple(issues)
    return (
        CoverageSummary(
            schema=COVERAGE_SCHEMA,
            source_path="coverage/README.md",
            source_sha256=hashlib.sha256(content).hexdigest(),
            entries=tuple(rows),
        ),
        (),
    )


def validate_coverage_roles(
    graph: Graph,
    coverage: CoverageSummary,
) -> tuple[CoverageRoleIssue, ...]:
    """Validate exposition and inventory evidence against *graph*.

    :func:`load_coverage` remains a syntax-only operation. Callers that already
    have a validated graph use this second phase to distinguish declaration
    exposition from module inventory. Audit reports each issue as a finding,
    except ``decomposed-without-declaration``, which it reports as a warning.
    Render prints every issue as a warning and still publishes, as it publishes
    a contract with ``MAPPED`` rows, so a blueprint keeps its site while its
    rows migrate.
    """

    contained: dict[str, list[str]] = {}
    for node in graph.nodes.values():
        if node.parent is not None:
            contained.setdefault(node.parent, []).append(node.id)

    issues: list[CoverageRoleIssue] = []
    inventoried: set[str] = set()
    catalog_nodes = {node_id for node_id, node in graph.nodes.items() if node.catalog}
    by_path = {node.path.resolve(): node_id for node_id, node in graph.nodes.items()}

    def article_path(node_id: str) -> str:
        return graph.nodes[node_id].path.relative_to(graph.blueprint_dir).as_posix()

    for entry in coverage.entries:
        role = {
            "DECOMPOSED": "declaration",
            "INVENTORIED": "catalog",
        }.get(entry.disposition)
        if role is None:
            continue

        targets = coverage_target_nodes(graph, coverage, entry.evidence, by_path=by_path)
        reached = {node_id: _leaves(contained, node_id) for node_id in targets}
        failing = [
            article_path(node_id)
            for node_id, leaves in reached.items()
            if not any(getattr(graph.nodes[leaf], role) is not None for leaf in leaves)
        ]
        if not targets or failing:
            offenders = _first(failing, 1) if failing else "its evidence"
            verb = "reach" if len(failing) > 1 else "reaches"
            leaves = set().union(*reached.values())
            if role == "declaration" and not (leaves and all(graph.nodes[leaf].catalog for leaf in leaves)):
                # Earlier versions accepted a DECOMPOSED row whatever its links
                # reached, so a link that reaches no declaration leaf only warns,
                # and the warning names every such link. A row that reaches
                # nothing but catalogs, which they could not express, fails.
                code = "decomposed-without-declaration"
                offenders = ", ".join(failing) or offenders
                reason = f"coverage area {entry.area!r} is DECOMPOSED, but {offenders} {verb} no declaration leaf"
            else:
                code = "coverage-role-mismatch"
                reason = (
                    f"coverage area {entry.area!r} is {entry.disposition}, but each roadmap "
                    f"link must resolve to a {role} leaf or a container with {role} descendants; "
                    f"{offenders} {verb} no {role} leaf"
                )
            issues.append(CoverageRoleIssue(entry.line, code, reason))

        if entry.disposition == "INVENTORIED":
            # Classify everything the row reaches. The role walk stops at
            # leaves, which would leave a catalog that contains articles
            # unclassified; audit reports that one as catalog-container.
            pending = list(targets)
            while pending:
                node_id = pending.pop()
                if node_id not in inventoried:
                    inventoried.add(node_id)
                    pending.extend(contained.get(node_id, ()))

    unclassified = sorted(article_path(node_id) for node_id in catalog_nodes - inventoried)
    if unclassified:
        noun = "article" if len(unclassified) == 1 else "articles"
        issues.append(
            CoverageRoleIssue(
                0,
                "unclassified-inventory",
                f"coverage contract leaves {len(unclassified)} catalog {noun} outside "
                f"INVENTORIED evidence ({_first(unclassified, 3)}); link each inventory "
                "area directly or through a containing roadmap article",
            )
        )
    return tuple(issues)


def _first(paths: list[str], shown: int) -> str:
    """Name the first *shown* paths, then count the rest."""

    rest = len(paths) - shown
    return ", ".join(paths[:shown]) + (f" and {rest} more" if rest > 0 else "")


def coverage_target_nodes(
    graph: Graph,
    coverage: CoverageSummary,
    evidence: str,
    *,
    by_path: dict[Path, str],
) -> tuple[str, ...]:
    """The roadmap nodes one coverage evidence cell visibly links, in link
    order and once each. External links, links to a fragment of the coverage
    page itself and links to files that are not nodes are left out; a link to
    an article names its node, fragment or not, and a link to a container names
    the container.

    *by_path* maps each article's resolved path to its node. The caller builds
    it once for all rows, since resolving every article's path per row would
    grow as rows times articles.
    """

    coverage_path = graph.blueprint_dir / coverage.source_path
    resolved: list[str] = []
    for target in link_targets(evidence):
        split = urlsplit(target)
        if split.scheme or split.netloc:
            continue
        raw_path = unquote(split.path)
        if not raw_path or "\x00" in raw_path:
            continue
        try:
            candidate = (coverage_path.parent / Path(raw_path)).resolve()
        except (OSError, RuntimeError, ValueError):
            continue
        node_id = by_path.get(candidate)
        if node_id is not None and node_id not in resolved:
            resolved.append(node_id)
    return tuple(resolved)


def _leaves(contained: dict[str, list[str]], root_id: str) -> set[str]:
    """Return the leaves at or beneath one coverage target."""

    found: set[str] = set()
    pending = [root_id]
    seen: set[str] = set()
    while pending:
        node_id = pending.pop()
        if node_id in seen:
            continue
        seen.add(node_id)
        children = contained.get(node_id, ())
        if children:
            pending.extend(children)
        else:
            found.add(node_id)
    return found


def contract_table(
    text: str, entries: Sequence[CoverageEntry]
) -> tuple[range, tuple[tuple[str, ...], ...]] | None:
    """The lines of ``text``, a page as render publishes it, that hold the
    coverage table, and each row's cells; None unless exactly one table there
    has the contract's header and its rows are ``entries``, area and
    disposition alike, in order.

    The table is found as :func:`load_coverage` finds it and ends at the first
    blank line, as it does. Render reads it from the page it publishes, where
    each link already points where the site puts its target, and the page can
    differ from the file the contract was read from: comments are gone.
    """

    view = content(text)
    lines = view.lines
    headers = [
        index
        for index in range(len(lines) - 1)
        if not view.is_hidden(index)
        and not view.is_hidden(index + 1)
        and _cells(lines[index]) == _EXPECTED_HEADER
        and len(separator := _cells(lines[index + 1])) == 3
        and all(_SEPARATOR.fullmatch(cell) for cell in separator)
    ]
    if len(headers) != 1:
        return None
    end = headers[0] + 2
    while end < len(lines) and lines[end].strip():
        end += 1
    source = text.splitlines()
    rows = tuple(_cells(source[index]) for index in range(headers[0] + 2, end))
    if len(rows) != len(entries) or any(
        len(row) != 3 or row[0] != entry.area or _inline_code(row[1]).upper() != entry.disposition
        for row, entry in zip(rows, entries)
    ):
        return None
    return range(headers[0], end), rows


def _parse_table(text: str) -> tuple[list[CoverageEntry], list[CoverageIssue]]:
    # Only published Markdown can carry the contract. Commented-out and
    # code-block tables are masked to blank lines first, which keeps every
    # surviving index aligned with the author's own line numbering.
    view = content(text)
    lines = view.lines
    source_lines = text.splitlines()
    header_indexes: list[int] = []
    for index in range(len(lines) - 1):
        if view.is_hidden(index) or view.is_hidden(index + 1):
            # The table is commented out or fenced, so it publishes nothing.
            continue
        if _cells(lines[index]) != _EXPECTED_HEADER:
            continue
        separator = _cells(lines[index + 1])
        if len(separator) != 3 or not all(_SEPARATOR.fullmatch(cell) for cell in separator):
            continue
        header_indexes.append(index)

    # Masking shows what the cells *say*; only the renderer knows whether any of
    # it publishes. Whether a table renders depends on its surroundings as much
    # as on its own two structural lines -- a comment can break the delimiter row
    # while preserving its column count, and a paragraph directly above the
    # header turns the whole thing into one lazy paragraph.
    page_tables = published_tables(text)
    contract_tables = [table for table in page_tables if table.headers == _EXPECTED_HEADER]
    if header_indexes and not contract_tables:
        return [], [
            CoverageIssue(
                header_indexes[0] + 1,
                "coverage table does not render as a table; check for an HTML comment in "
                "the header or separator, and for a missing blank line above it",
            )
        ]
    if not header_indexes and contract_tables:
        # The page shows a contract table we did not recognise, which means it is
        # not in the top-level form the audit reads. Name a quoted table directly;
        # otherwise retain the canonical outer-pipe guidance.
        blockquote_index = _blockquoted_header_index(lines, view)
        if blockquote_index is not None:
            return [], [
                CoverageIssue(
                    blockquote_index + 1,
                    "coverage table must be a top-level table; remove the blockquote markers",
                )
            ]
        return [], [
            CoverageIssue(
                0,
                "coverage table must be written with a leading and trailing pipe on every row",
            )
        ]

    if not header_indexes:
        return [], [CoverageIssue(0, "coverage contract has no 'Area | Coverage | Evidence' table")]
    if len(header_indexes) > 1:
        return [], [CoverageIssue(header_indexes[1] + 1, "coverage contract has multiple coverage tables")]
    if len(contract_tables) > 1:
        # One source table but several on the page: which one carries the
        # contract is ambiguous, and the reader cannot tell either.
        return [], [
            CoverageIssue(header_indexes[0] + 1, "coverage contract has multiple coverage tables")
        ]

    header_index = header_indexes[0]
    entries: list[CoverageEntry] = []
    issues: list[CoverageIssue] = []
    seen_areas: dict[str, int] = {}
    parsed_rows: list[tuple[str, ...]] = []
    row_indexes: list[int] = []
    for index in range(header_index + 2, len(lines)):
        raw = lines[index]
        if view.ends_block(index):
            # A blank line the author typed ends the table. Hidden content also
            # ends it, for every renderer as well as for us, so any row written
            # below it is published by nobody and must be reported.
            break
        if not raw.strip():
            issues.extend(_unpublished_row_issues(view, index))
            break
        cells = _cells(raw)
        line_number = index + 1
        # A renderer splits cells before it strips comments, so a comment that
        # contains a pipe changes the column layout a reader sees. Reject the
        # disagreement rather than parse a different table than the one shown.
        if len(_cells(source_lines[index])) != len(cells):
            issues.append(
                CoverageIssue(
                    line_number,
                    "an HTML comment changes this coverage row's column layout",
                )
            )
            continue
        if len(cells) != 3:
            issues.append(CoverageIssue(line_number, "coverage row must have exactly three columns"))
            continue
        area, disposition_text, evidence = cells
        parsed_rows.append(cells)
        row_indexes.append(index)
        disposition = _inline_code(disposition_text).upper()
        if not area:
            issues.append(CoverageIssue(line_number, "coverage area is empty"))
        if disposition not in COVERAGE_DISPOSITIONS:
            allowed = ", ".join(COVERAGE_DISPOSITIONS)
            issues.append(
                CoverageIssue(line_number, f"unknown coverage disposition {disposition_text!r}; expected {allowed}")
            )
        if not evidence:
            issues.append(CoverageIssue(line_number, "coverage evidence is empty"))
        normalized_area = area.casefold()
        if normalized_area in seen_areas:
            issues.append(
                CoverageIssue(
                    line_number,
                    f"duplicate coverage area {area!r}; first declared at line {seen_areas[normalized_area]}",
                )
            )
        else:
            seen_areas[normalized_area] = line_number
        if area and disposition in COVERAGE_DISPOSITIONS and evidence:
            entries.append(CoverageEntry(area, disposition, evidence, line_number))

    if not entries and not issues:
        issues.append(CoverageIssue(header_index + 1, "coverage table has no rows"))
    if not issues:
        issues.extend(
            _correlation_issues(
                source_lines,
                contract_tables[0],
                page_tables,
                row_indexes,
                parsed_rows,
                header_index,
            )
        )
    return entries, issues


def _correlation_issues(
    source_lines: list[str],
    published: PublishedTable,
    page_tables: list[PublishedTable],
    row_indexes: list[int],
    parsed_rows: list[tuple[str, ...]],
    header_index: int,
) -> list[CoverageIssue]:
    """Check the rows we validated are the rows the page actually shows.

    Equal content is not proof of provenance. A canonical-looking table that
    renders as a paragraph, sitting above an unrelated raw-HTML table with the
    same rows, would satisfy any comparison of values while publishing nothing
    itself. So the source rows are rendered again carrying a marker, and the
    published table has to be the one that marker turns up in.

    Substituting rows is only sound if it changes nothing else, and that is not
    something to assume: an unclosed ``<style>`` inside a row swallows the rest of
    the document, so removing that row *exposes* tables the page never published,
    one of which can then supply the marker. The trace therefore has to leave the
    page's topology intact -- same tables, same order, same headers, identical
    rows everywhere except the one position being traced. Anything else means the
    substitution changed the document rather than only the rows, and the trace
    says nothing about the original.
    """

    marked = list(source_lines)
    marker = _unique_marker("\n".join(source_lines), page_tables)
    markers = []
    for position, index in enumerate(row_indexes):
        token = f"{marker}{position}"
        markers.append(token)
        marked[index] = f"| {token} | {token} | {token} |"
    untraceable = [
        CoverageIssue(
            header_index + 1,
            "coverage rows are not the rows the page publishes; the table a reader "
            "sees was not produced by these lines",
        )
    ]
    unstable = [
        CoverageIssue(
            header_index + 1,
            "coverage rows cannot be traced to the table the page publishes because a "
            "row here changes what else the page renders; check for an unclosed element "
            "or a table inside a cell",
        )
    ]
    marked_tables = published_tables("\n".join(marked))
    if len(marked_tables) != len(page_tables):
        return unstable
    moved = [
        position
        for position, (before, after) in enumerate(zip(page_tables, marked_tables))
        if before != after
    ]
    if not moved:
        # Substituting the rows changed nothing a reader sees, so these lines
        # published nothing.
        return untraceable
    if len(moved) > 1:
        return unstable
    position = moved[0]
    traced = marked_tables[position]
    if page_tables[position] != published or traced.headers != page_tables[position].headers:
        return unstable
    if [row[0] for row in traced.rows] != markers:
        return untraceable

    shown = [tuple(rendered_visible_text(cell) for cell in row) for row in parsed_rows]
    if published.rows == tuple(shown):
        return []
    if len(published.rows) != len(shown):
        detail = (
            f"the page shows {len(published.rows)} row(s) and the contract declares {len(shown)}"
        )
    else:
        differing = next(
            (
                position
                for position, (page, source) in enumerate(zip(published.rows, shown))
                if page != source
            ),
            0,
        )
        detail = (
            f"row {differing + 1} reads {' | '.join(shown[differing])!r} here "
            f"but {' | '.join(published.rows[differing])!r} on the page"
        )
    return [
        CoverageIssue(
            header_index + 1,
            f"coverage rows do not match the table the page publishes; {detail}",
        )
    ]


def _unique_marker(text: str, page_tables: list[PublishedTable]) -> str:
    """Return a marker neither the source nor the published page can produce.

    A fixed marker is only a convention, and provenance that rests on a
    convention can be arranged around: an author who writes the marker as an area
    lets an unrelated table answer for their own. Checking the source alone is not
    enough either, because rendering *synthesises* text that the source never
    contained literally -- ``&#97;utoformcoveragerowmarker0`` and
    ``autoform<span></span>coveragerowmarker0`` both normalise to the marker. The
    comparison the check performs is against published cell text, so that is what
    the marker has to be absent from. Growing the candidate until it appears in
    neither keeps the check deterministic while making the collision impossible
    rather than unlikely. Testing the stem is enough, since every per-row token
    contains it.
    """

    corpus = "\n".join(
        [text, *(cell for table in page_tables for row in (table.headers, *table.rows) for cell in row)]
    )
    marker = _ROW_MARKER
    while marker in corpus:
        marker += "x"
    return marker


def _blockquoted_header_index(lines: tuple[str, ...], view: Content) -> int | None:
    for index in range(len(lines) - 1):
        if view.is_hidden(index) or view.is_hidden(index + 1):
            continue
        header = re.sub(r"^ {0,3}>[ \t]?", "", lines[index], count=1)
        separator_line = re.sub(r"^ {0,3}>[ \t]?", "", lines[index + 1], count=1)
        if header == lines[index] or separator_line == lines[index + 1]:
            continue
        separator = _cells(separator_line)
        if _cells(header) == _EXPECTED_HEADER and len(separator) == 3 and all(
            _SEPARATOR.fullmatch(cell) for cell in separator
        ):
            return index
    return None


def _looks_like_row(line: str) -> bool:
    """Whether ``line`` is the shape of a table row the renderer would accept.

    Deliberately looser than :func:`_cells`, which demands both outer pipes.
    Python-Markdown accepts ``A | OUT | reason`` and ``| A | OUT | reason`` as
    rows just as readily, so a stranded row written either way has to be
    reported rather than passed over for failing the canonical form.
    """

    bare = INLINE_CODE.sub("", line).strip()
    if not bare:
        return False
    return bare.startswith("|") or bare.count("|") >= 2


def _unpublished_row_issues(view: Content, start: int) -> list[CoverageIssue]:
    """Report rows written after hidden content inside the table body.

    The table has already ended at ``start``. Anything shaped like a table row
    between there and the next blank line the author actually typed looks like a
    declaration they expected to count, so name each one rather than let the
    contract shrink in silence. Row shape is judged loosely, by
    :func:`_looks_like_row`: a row with the wrong column count, or written
    without its outer pipes, is still a row somebody meant to declare.
    Trailing notes with no rows after them are left alone.
    """

    issues: list[CoverageIssue] = []
    for index in range(start, len(view.lines)):
        if view.ends_block(index):
            break
        if _looks_like_row(view.lines[index]):
            issues.append(
                CoverageIssue(
                    index + 1,
                    "coverage row follows hidden content and would not be published; "
                    "move the comment or code block below the table",
                )
            )
    return issues


def _validate_evidence(
    entries: list[CoverageEntry],
    *,
    blueprint: Path,
    coverage_path: Path,
    unpublished: tuple[Path, ...],
    accepted: Mapping[Path, frozenset[str] | None] | None = None,
) -> list[CoverageIssue]:
    issues: list[CoverageIssue] = []
    roadmap = (blueprint / "roadmap").resolve()
    for entry in entries:
        visible_evidence = _visible_markdown(entry.evidence)
        if not _has_substance(visible_evidence):
            issues.append(CoverageIssue(entry.line, "coverage evidence has no substantive content"))
            continue
        if _is_placeholder(visible_evidence):
            issues.append(CoverageIssue(entry.line, "coverage evidence is a placeholder"))
            continue
        if entry.disposition not in {"DECOMPOSED", "INVENTORIED"}:
            continue

        disposition = entry.disposition
        targets = link_targets(entry.evidence)
        if not targets:
            issues.append(
                CoverageIssue(
                    entry.line,
                    f"{disposition} coverage evidence must link to at least one roadmap article",
                )
            )
            continue
        # Every link offered as proof of decomposition must resolve, using the
        # audit's rules so `render` cannot publish evidence the audit rejects.
        # One good link beside a broken one is a broken claim.
        broken: list[str] = []
        for target in targets:
            problem = local_target_issue(
                coverage_path, target, blueprint, label="coverage", unpublished=unpublished, accepted=accepted
            )
            if problem is not None:
                broken.append(problem[1])
        if broken:
            issues.extend(CoverageIssue(entry.line, reason) for reason in broken)
            continue
        if not any(_is_roadmap_article(target, coverage_path=coverage_path, roadmap=roadmap) for target in targets):
            issues.append(
                CoverageIssue(
                    entry.line,
                    f"{disposition} coverage evidence has no link to an existing roadmap article",
                )
            )
    return issues


def _visible_markdown(value: str) -> str:
    """Return the text of ``value`` a reader would actually see as evidence.

    Inline code is removed outright rather than unwrapped: it is illustration
    rather than justification, so a cell whose only content is a code span
    states no reason at all. Everything else is reduced the way a renderer
    reduces it, which matters because a URL, an HTML tag, and an entity all
    carry word characters while showing the reader nothing. ``[ ](missing.md)``
    publishes an empty link, not evidence.
    """

    return rendered_visible_text(INLINE_CODE.sub("", value))


def _is_roadmap_article(target: str, *, coverage_path: Path, roadmap: Path) -> bool:
    parsed = urlsplit(target)
    if parsed.scheme or parsed.netloc:
        return False
    # None only for a link load_coverage has already reported through local_target_issue.
    candidate = resolved_path(coverage_path.parent / unquote(parsed.path))
    return (
        candidate is not None
        and candidate.is_relative_to(roadmap)
        and os.path.isfile(candidate)
        and candidate.suffix.casefold() == ".md"
    )


def _cells(line: str) -> tuple[str, ...]:
    stripped = line.strip()
    if not stripped.startswith("|") or not stripped.endswith("|"):
        return ()
    cells: list[str] = []
    current: list[str] = []
    escaped = False
    for character in stripped[1:-1]:
        if escaped:
            current.append(character if character == "|" else f"\\{character}")
            escaped = False
        elif character == "\\":
            escaped = True
        elif character == "|":
            cells.append("".join(current).strip())
            current = []
        else:
            current.append(character)
    if escaped:
        current.append("\\")
    cells.append("".join(current).strip())
    return tuple(cells)


def _inline_code(value: str) -> str:
    if len(value) >= 2 and value.startswith("`") and value.endswith("`"):
        return value[1:-1].strip()
    return value.strip()


__all__ = [
    "COVERAGE_DISPOSITIONS",
    "COVERAGE_SCHEMA",
    "CoverageEntry",
    "CoverageIssue",
    "CoverageRoleIssue",
    "CoverageSummary",
    "contract_table",
    "coverage_target_nodes",
    "load_coverage",
    "validate_coverage_roles",
]
