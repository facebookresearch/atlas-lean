"""The whole-project map's per-level data, built from search-index records and typed relations."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from autoform_cli import map_levels
from autoform_cli.ui import project_map, site_index
from autoform_cli.ui.graph_views import GraphView, ViewEdge, ViewNode


def _scope(node_id: str, parent: str | None, title: str, **extra: object) -> dict[str, object]:
    return {"id": node_id, "kind": "scope", "title": title, "parent": parent, "result": False, **extra}


def _result(node_id: str, parent: str, title: str, status: str = "fully_proved", **extra: object) -> dict[str, object]:
    return {"id": node_id, "kind": "node", "title": title, "parent": parent, "result": True, "status": status, **extra}


def _library() -> tuple[list[dict[str, object]], list[tuple[str, str, int, int]]]:
    records = [
        _scope("roadmap", None, "Library"),
        _scope("Algebra", "roadmap", "Algebra", area="Algebra & Number Theory"),
        _scope("Algebra/MathlibExt", "Algebra", "MathlibExt", navigation="collection"),
        _scope("Algebra/MathlibExt/part-01", "Algebra/MathlibExt", "Groups to Rings", navigation="transparent"),
        _scope("Algebra/MathlibExt/part-01/groups", "Algebra/MathlibExt/part-01", "Groups", navigation="module"),
        _result("Algebra/MathlibExt/part-01/groups/lagrange", "Algebra/MathlibExt/part-01/groups", "Lagrange", lean="Subgroup.card_dvd"),
        _result("Algebra/MathlibExt/part-01/groups/cauchy", "Algebra/MathlibExt/part-01/groups", "Cauchy", status="can_prove"),
        _scope("NumberTheory", "roadmap", "Number Theory", area="Algebra & Number Theory"),
        _result("NumberTheory/euclid", "NumberTheory", "Euclid", status="fully_proved"),
        _scope("Analysis", "roadmap", "Analysis", area="Analysis & Probability"),
        _scope("Analysis/WantedExt", "Analysis", "WantedExt", navigation="collection"),
        _scope("Analysis/WantedExt/series", "Analysis/WantedExt", "Series", navigation="module"),
        _result("Analysis/WantedExt/series/abel", "Analysis/WantedExt/series", "Abel summation", status="planned"),
    ]
    # (user, used, statement links, proof links): Abel summation uses Lagrange; Cauchy uses Lagrange in its proof.
    relations = [
        ("Analysis/WantedExt/series/abel", "Algebra/MathlibExt/part-01/groups/lagrange", 1, 0),
        ("Algebra/MathlibExt/part-01/groups/cauchy", "Algebra/MathlibExt/part-01/groups/lagrange", 0, 1),
    ]
    return records, relations


def _part(files: dict[str, object], part_id: str) -> dict[str, object]:
    return files[f"parts/{project_map.part_file(part_id)}"]["parts"][part_id]  # type: ignore[index,return-value]


def test_collections_and_pagination_are_flattened_and_collections_become_facets() -> None:
    files = project_map.build_project_map(*_library())
    groups = _part(files, "Algebra/MathlibExt/part-01/groups")
    assert groups["path"] == [["region:Algebra & Number Theory", "Algebra & Number Theory"], ["Algebra", "Algebra"],
                              ["Algebra/MathlibExt/part-01/groups", "Groups"]]
    assert [row["facet"] for row in groups["results"]] == ["MathlibExt", "MathlibExt"]
    # Results keep reading order, not id order.
    assert [row["title"] for row in groups["results"]] == ["Lagrange", "Cauchy"]
    algebra = _part(files, "Algebra")
    assert [child["id"] for child in algebra["children"]] == ["Algebra/MathlibExt/part-01/groups"]
    assert all("Algebra/MathlibExt" not in shard["parts"] for key, shard in files.items() if key.startswith("parts/"))
    assert files["index.json"]["facets"] == ["MathlibExt", "WantedExt"]


def test_authored_areas_become_regions_and_projects_without_them_use_chapters() -> None:
    records, relations = _library()
    regions = project_map.build_project_map(records, relations)["index.json"]["regions"]
    # Analysis is alone in its area, so the chapter stands for the area instead of adding a level.
    assert [region["id"] for region in regions] == ["region:Algebra & Number Theory", "Analysis"]
    assert [region["results"] for region in regions] == [3, 1]
    plain = [{key: value for key, value in record.items() if key != "area"} for record in records]
    # Without areas the chapters are the regions, in reading order.
    assert [region["id"] for region in project_map.build_project_map(plain, relations)["index.json"]["regions"]] == [
        "Algebra", "NumberTheory", "Analysis"]


def test_a_source_text_track_is_drawn_only_when_it_holds_results() -> None:
    records = [
        _scope("roadmap", None, "Library"),
        _scope("Geometry", "roadmap", "Geometry", area="Geometry"),
        _result("Geometry/euclid", "Geometry", "Euclid"),
        _scope("Analysis", "roadmap", "Analysis", area="Analysis"),
        _result("Analysis/ftc", "Analysis", "Fundamental theorem"),
        _scope("notes", "roadmap", "Reading notes", navigation="source"),
        _scope("notes/week-1", "notes", "Week 1"),
        {"id": "notes/week-1/summary", "kind": "node", "title": "Summary", "parent": "notes/week-1", "result": False},
        _scope("appendix", "roadmap", "Appendix", navigation="source"),
        _result("appendix/lemma", "appendix", "Appendix lemma"),
    ]
    files = project_map.build_project_map(records, [])
    regions = [region["id"] for region in files["index.json"]["regions"]]
    # The notes hold no results, so they stay in Browse and the chapters with areas don't gain an "Other" region for them.
    assert "notes" not in regions and not any(region.startswith("notes/") for region in regions), regions
    assert regions == ["Geometry", "Analysis", "appendix"], regions


def test_a_part_that_names_another_area_joins_that_area() -> None:
    records = [
        _scope("roadmap", None, "Library"),
        _scope("Geometry", "roadmap", "Geometry", area="Geometry"),
        _result("Geometry/euclid", "Geometry", "Euclid"),
        _scope("Geometry/measure", "Geometry", "Measure", area="Analysis", navigation="module"),
        _result("Geometry/measure/lebesgue", "Geometry/measure", "Lebesgue"),
        _scope("Geometry/measure/outer", "Geometry/measure", "Outer measure", navigation="module"),
        _result("Geometry/measure/outer/caratheodory", "Geometry/measure/outer", "Caratheodory"),
        _scope("Calculus", "roadmap", "Calculus", area="Analysis"),
        _result("Calculus/ftc", "Calculus", "Fundamental theorem"),
    ]
    files = project_map.build_project_map(records, [])
    regions = {region["id"]: (region["title"], region["results"]) for region in files["index.json"]["regions"]}
    # Measure sits in the Geometry chapter but is authored as Analysis: it is counted there, with what it holds.
    assert regions == {"Geometry": ("Geometry", 1), "region:Analysis": ("Analysis", 3)}
    assert [step for step, _title in _part(files, "Geometry/measure/outer")["path"]] == [
        "region:Analysis", "Geometry/measure", "Geometry/measure/outer"]
    # An area no chapter names is a finer one inside the chapter's, so the part stays where it was written.
    finer = [record for record in records if not str(record["id"]).startswith("Calculus")]
    files = project_map.build_project_map([*finer, _scope("Algebra", "roadmap", "Algebra", area="Algebra"),
                                           _result("Algebra/x", "Algebra", "X")], [])
    assert {region["id"]: region["results"] for region in files["index.json"]["regions"]} == {"Geometry": 3, "Algebra": 1}
    assert [step for step, _title in _part(files, "Geometry/measure")["path"]] == ["Geometry", "Geometry/measure"]


def test_public_api_counts_outside_users_and_imports_count_outside_dependencies() -> None:
    files = project_map.build_project_map(*_library())
    regions = {region["id"]: region for region in files["index.json"]["regions"]}
    algebra, analysis = regions["region:Algebra & Number Theory"], regions["Analysis"]
    # Abel summation (Analysis) uses Lagrange (Algebra): Lagrange is the region's public API, Analysis imports it.
    assert algebra["api"] == [["Algebra/MathlibExt/part-01/groups/lagrange", "Lagrange", 1]]
    assert (algebra["api_total"], algebra["imports_total"]) == (1, 0)
    assert (analysis["api_total"], analysis["imports_total"]) == (0, 1)
    # Cauchy's use of Lagrange stays inside the part, so it is internal, not API.
    groups = _part(files, "Algebra/MathlibExt/part-01/groups")
    assert groups["result_edges"] == [["Algebra/MathlibExt/part-01/groups/cauchy", "Algebra/MathlibExt/part-01/groups/lagrange", 0, 1]]
    assert groups["boundary_edges"] == [["Analysis/WantedExt/series/abel", "Algebra/MathlibExt/part-01/groups/lagrange", 1, 0]]
    assert groups["outside"] == [["Analysis/WantedExt/series/abel", "Abel summation", ["Analysis", "Analysis/WantedExt/series"]]]


def test_links_are_summed_between_the_siblings_below_their_common_ancestor() -> None:
    records, relations = _library()
    relations.append(("Algebra/MathlibExt/part-01/groups/lagrange", "Analysis/WantedExt/series/abel", 0, 2))
    relations.append(("NumberTheory/euclid", "Algebra/MathlibExt/part-01/groups/lagrange", 1, 0))
    files = project_map.build_project_map(records, relations)
    assert files["index.json"]["region_edges"] == [
        ["Analysis", "region:Algebra & Number Theory", 1, 0],
        ["region:Algebra & Number Theory", "Analysis", 0, 2],
    ]
    # Inside the region, Number Theory uses Algebra.
    assert _part(files, "region:Algebra & Number Theory")["edges"] == [["NumberTheory", "Algebra", 1, 0]]


def _origins_library() -> tuple[list[dict[str, object]], list[tuple[str, str, int, int, str]], dict[str, str]]:
    """Results in leaf parts only, with where their declarations are, and each relation with the origin it has."""
    records = [
        _scope("roadmap", None, "Library"),
        _scope("Algebra", "roadmap", "Algebra"),
        _scope("Algebra/groups", "Algebra", "Groups", navigation="module"),
        _result("Algebra/groups/lagrange", "Algebra/groups", "Lagrange"),
        _result("Algebra/groups/sylow", "Algebra/groups", "Sylow"),
        _scope("Algebra/rings", "Algebra", "Rings", navigation="module"),
        _result("Algebra/rings/noether", "Algebra/rings", "Noether"),
        _result("Algebra/rings/krull", "Algebra/rings", "Krull", status="planned"),
        _scope("Analysis", "roadmap", "Analysis"),
        _scope("Analysis/series", "Analysis", "Series", navigation="module"),
        _result("Analysis/series/abel", "Analysis/series", "Abel"),
        _result("Analysis/series/cesaro", "Analysis/series", "Cesaro"),
        _result("Analysis/series/tauber", "Analysis/series", "Tauber", status="planned"),
    ]
    declared_in = {
        "Algebra/groups/lagrange": "mathlib", "Algebra/groups/sylow": "project", "Algebra/rings/noether": "project",
        "Analysis/series/abel": "project", "Analysis/series/cesaro": "mathlib",
    }
    relations = [
        ("Algebra/rings/noether", "Algebra/groups/sylow", 1, 0, "compiled"),
        ("Algebra/rings/noether", "Algebra/groups/lagrange", 0, 1, "bridge"),
        # Krull has no declaration, so what it records is planned, whatever it uses.
        ("Algebra/rings/krull", "Algebra/groups/lagrange", 1, 0, "planned"),
        ("Analysis/series/abel", "Algebra/rings/noether", 1, 0, "compiled"),
        ("Analysis/series/cesaro", "Algebra/groups/lagrange", 1, 0, "mathlib"),
        ("Analysis/series/tauber", "Analysis/series/cesaro", 0, 1, "planned"),
        ("Analysis/series/abel", "Analysis/series/cesaro", 1, 0, "bridge"),
        # A link to a result without a declaration, and one from Mathlib into the project, are no Lean's.
        ("Algebra/groups/sylow", "Algebra/rings/krull", 1, 0, "planned"),
        ("Analysis/series/cesaro", "Algebra/groups/sylow", 0, 1, "planned"),
    ]
    return records, relations, declared_in


def test_links_say_where_they_come_from_and_the_origins_partition_the_totals() -> None:
    records, relations, declared_in = _origins_library()
    files = project_map.build_project_map(records, [row[:4] for row in relations], declared_in=declared_in)
    assert files["index.json"]["origins"] == ["planned", "compiled", "bridge", "mathlib"]
    # Totals, then compiled, bridge and mathlib, less the trailing pairs that are zero.
    assert files["index.json"]["region_edges"] == [["Analysis", "Algebra", 2, 1, 1, 0, 0, 0, 1, 0]]
    assert _part(files, "Algebra")["edges"] == [
        ["Algebra/groups", "Algebra/rings", 1, 0], ["Algebra/rings", "Algebra/groups", 2, 1, 1, 0, 0, 1]]
    # A link between results has its origin's code unless it is planned.
    code = {(user, used): project_map.ORIGINS.index(kind) for user, used, _statement, _proof, kind in relations}
    links = [link for part in ("Algebra/groups", "Algebra/rings", "Analysis/series")
             for key in ("result_edges", "boundary_edges") for link in _part(files, part)[key]]
    assert {(link[0], link[1]) for link in links} == set(code)
    assert all(link[4:] == ([code[link[0], link[1]]] if code[link[0], link[1]] else []) for link in links)
    # Summed over the links between parts, each origin holds its relations between results in different parts, and
    # planned is what the others leave of the totals.
    home = {record["id"]: record["parent"] for record in records if record["result"]}
    found = {kind: [0, 0] for kind in project_map.ORIGINS}
    for link in files["index.json"]["region_edges"] + _part(files, "Algebra")["edges"] + _part(files, "Analysis")["edges"]:
        weights = link[2:] + [0] * (2 * len(project_map.ORIGINS) - len(link[2:]))
        for side in (0, 1):
            found["planned"][side] += weights[side] - sum(weights[side + 2::2])
            for at, kind in enumerate(project_map.ORIGINS[1:], start=1):
                found[kind][side] += weights[2 * at + side]
    assert found == {kind: [sum(row[2 + side] for row in relations if row[4] == kind and home[row[0]] != home[row[1]])
                            for side in (0, 1)] for kind in project_map.ORIGINS}
    assert found == {"planned": [2, 1], "compiled": [2, 0], "bridge": [0, 1], "mathlib": [1, 0]}


def test_a_map_whose_links_are_all_planned_is_the_map_without_origins(tmp_path: Path) -> None:
    records, relations = _library()
    # Lagrange restates a Mathlib declaration, but neither result that uses it has a declaration of its own.
    mathlib_only = {"Algebra/MathlibExt/part-01/groups/lagrange": "mathlib"}
    for name, declared_in in (("without", None), ("none", {}), ("planned", mathlib_only)):
        files = project_map.build_project_map(records, relations, declared_in=declared_in)
        project_map.write_project_map(tmp_path / name, files)
    written = sorted(path.relative_to(tmp_path / "without") for path in (tmp_path / "without").rglob("*.json"))
    for name in ("none", "planned"):
        assert sorted(path.relative_to(tmp_path / name) for path in (tmp_path / name).rglob("*.json")) == written
        assert all((tmp_path / name / path).read_bytes() == (tmp_path / "without" / path).read_bytes()
                   for path in written)
    assert "origins" not in json.loads((tmp_path / "without/index.json").read_text(encoding="utf-8"))


def test_the_other_origins_may_not_leave_planned_less_than_nothing() -> None:
    assert project_map._link_weights("a", "b", [3, 2, 1, 0, 0, 2, 0, 0]) == [3, 2, 1, 0, 0, 2]
    assert project_map._link_weights("a", "b", [3, 2, 0, 0, 0, 0, 0, 0]) == [3, 2]
    with pytest.raises(ValueError, match="the link from a to b has more proof links by origin than in all"):
        project_map._link_weights("a", "b", [3, 1, 1, 1, 0, 1, 0, 0])
    with pytest.raises(ValueError, match="in the project or in Mathlib, not 'lean'"):
        project_map.build_project_map(*_library(), declared_in={"NumberTheory/euclid": "lean"})


def test_each_part_names_the_parts_it_builds_on_and_the_parts_that_use_it_at_its_own_depth() -> None:
    records, relations = _library()
    records.append(_result("Algebra/basics", "Algebra", "Basics"))
    relations += [
        ("NumberTheory/euclid", "Algebra/MathlibExt/part-01/groups/lagrange", 1, 0),
        ("Analysis/WantedExt/series/abel", "NumberTheory/euclid", 0, 1),
        # Results in a part's own parent are not another part.
        ("Algebra/MathlibExt/part-01/groups/cauchy", "Algebra/basics", 1, 0),
    ]
    files = project_map.build_project_map(records, relations)
    # Each row: the other part, its title, its parent's title, and how many of its results are involved.
    assert _part(files, "Analysis")["links"]["uses"] == [["region:Algebra & Number Theory", "Algebra & Number Theory", None, 2]]
    series = _part(files, "Analysis/WantedExt/series")["links"]
    assert series["uses"] == [["Algebra", "Algebra", "Algebra & Number Theory", 1],
                              ["NumberTheory", "Number Theory", "Algebra & Number Theory", 1]]
    assert (series["uses_total"], series["used_by"], series["used_by_total"]) == (2, [], 0)
    algebra = _part(files, "Algebra")["links"]
    assert algebra["used_by"] == [["NumberTheory", "Number Theory", "Algebra & Number Theory", 1],
                                  ["Analysis/WantedExt/series", "Series", "Analysis", 1]]
    # A part deeper than the other side names the other's deepest part.
    groups = _part(files, "Algebra/MathlibExt/part-01/groups")["links"]
    assert [row[0] for row in groups["used_by"]] == ["NumberTheory", "Analysis/WantedExt/series"]
    assert (groups["uses"], groups["uses_total"]) == ([], 0)


def test_wide_parts_are_grouped_into_linked_communities_and_one_standalone_group() -> None:
    records = [_scope("roadmap", None, "Library"), _scope("Big", "roadmap", "Big subject")]
    relations = []
    for index in range(40):
        records.append(_scope(f"Big/t{index:02d}", "Big", f"Topic {index:02d}", navigation="module"))
        records.append(_result(f"Big/t{index:02d}/r", f"Big/t{index:02d}", f"Result {index:02d}"))
    # Topics 0-2 link to each other; topics 3-4 link; the other 35 link to nothing.
    relations += [("Big/t01/r", "Big/t00/r", 1, 0), ("Big/t02/r", "Big/t01/r", 1, 0), ("Big/t04/r", "Big/t03/r", 0, 1)]
    files = project_map.build_project_map(records, relations)
    big = _part(files, "Big")
    titles = {child["id"]: child["title"] for child in big["children"]}
    assert len(big["children"]) == 3
    # Generated groups are pages of their parent, numbered as the map shows them: the two communities, then the rest.
    assert titles == {"Big/~1": "Big subject, 1 of 3", "Big/~2": "Big subject, 2 of 3", "Big/~3": "Big subject, 3 of 3"}
    assert [child["id"] for child in _part(files, "Big/~1")["children"]] == ["Big/t00", "Big/t01", "Big/t02"]
    assert [child["id"] for child in _part(files, "Big/~2")["children"]] == ["Big/t03", "Big/t04"]
    assert all(child["grouped"] for child in big["children"])
    # 35 standalone topics are too many for one level, so they split in reading order.
    standalone = _part(files, "Big/~3")
    assert [child["title"] for child in standalone["children"]] == ["Big subject, 3 of 3, 1 of 2", "Big subject, 3 of 3, 2 of 2"]
    assert [child["title"] for child in _part(files, "Big/~3/~1")["children"]][:3] == ["Topic 05", "Topic 06", "Topic 07"]
    # The groups' links survive one level up, summed per pair of groups.
    assert _part(files, "Big/~1")["edges"] == [["Big/t01", "Big/t00", 1, 0], ["Big/t02", "Big/t01", 1, 0]]
    rebuilt = project_map.build_project_map(records, relations)
    assert rebuilt == files, "the same data must give the same groups, ids and files"


def test_no_level_holds_more_parts_than_the_group_limit() -> None:
    # 36 linked pairs and 40 standalone topics: more communities than fit on one level, more loners than fit in one group.
    records = [_scope("roadmap", None, "Library"), _scope("Big", "roadmap", "Big subject")]
    for index in range(112):
        records.append(_scope(f"Big/t{index:03d}", "Big", f"Topic {index:03d}", navigation="module"))
        # The last pair is the heaviest, so it keeps its place on the level though it reads last.
        for result in range(3 if index in (70, 71) else 1):
            records.append(_result(f"Big/t{index:03d}/r{result}", f"Big/t{index:03d}", f"Result {index:03d}.{result}"))
    relations = [(f"Big/t{index + 1:03d}/r0", f"Big/t{index:03d}/r0", 1, 0) for index in range(0, 72, 2)]
    files = project_map.build_project_map(records, relations)
    bodies = {part: body for name, shard in files.items() if name.startswith("parts/") for part, body in shard["parts"].items()}
    assert max(len(body["children"]) for body in bodies.values()) <= project_map.GROUP_LIMIT

    def holds(part: str) -> list[str]:
        return [child["id"] for child in bodies[part]["children"]]

    big = {child["title"]: child["id"] for child in bodies["Big"]["children"]}
    assert list(big) == [f"Big subject, {number} of 30" for number in range(1, 31)]
    # 27 pairs keep their places in reading order; the 8 lightest pairs share the 28th group; the heaviest pair keeps
    # its place though it reads last of the pairs; the standalone topics come last.
    assert [holds(big[f"Big subject, {number} of 30"]) for number in (1, 27, 29)] == [
        ["Big/t000", "Big/t001"], ["Big/t052", "Big/t053"], ["Big/t070", "Big/t071"]]
    crowd = big["Big subject, 28 of 30"]
    assert [child["title"] for child in bodies[crowd]["children"]] == [f"Big subject, 28 of 30, {k} of 8" for k in range(1, 9)]
    assert [holds(group) for group in holds(crowd)] == [[f"Big/t{index:03d}", f"Big/t{index + 1:03d}"] for index in range(54, 70, 2)]
    chunks = {child["title"]: child["id"] for child in bodies[big["Big subject, 30 of 30"]]["children"]}
    assert list(chunks) == ["Big subject, 30 of 30, 1 of 2", "Big subject, 30 of 30, 2 of 2"]
    assert [child["title"] for child in bodies[chunks["Big subject, 30 of 30, 1 of 2"]]["children"]] == [
        f"Topic {index:03d}" for index in range(72, 92)]


def test_a_community_too_big_for_one_level_splits_along_its_links() -> None:
    # One path through the 70 topics: up the even ones, then back down the odd ones.
    records = [_scope("roadmap", None, "Library"), _scope("Big", "roadmap", "Big subject")]
    for index in range(70):
        records.append(_scope(f"Big/t{index:02d}", "Big", f"Topic {index:02d}", navigation="module"))
        records.append(_result(f"Big/t{index:02d}/r", f"Big/t{index:02d}", f"Result {index:02d}"))
    path = [*range(0, 70, 2), *range(69, 0, -2)]
    relations = [(f"Big/t{later:02d}/r", f"Big/t{earlier:02d}/r", 1, 0) for earlier, later in zip(path, path[1:])]
    files = project_map.build_project_map(records, relations)
    big = _part(files, "Big")
    # A single community would only repeat Big, so its runs take its place: three stretches of the path, cut twice.
    runs = {child["title"]: child["id"] for child in big["children"]}
    assert list(runs) == ["Big subject, 1 of 3", "Big subject, 2 of 3", "Big subject, 3 of 3"]
    for title, stretch in zip(runs, (path[:23], path[46:], path[23:46])):
        assert {child["id"] for child in _part(files, runs[title])["children"]} == {f"Big/t{index:02d}" for index in stretch}
    assert len(big["edges"]) == 2


def test_search_table_rebuilds_every_path_and_stores_short_ids() -> None:
    files = project_map.build_project_map(*_library())
    search = files["search.json"]
    assert "moved" not in search
    parts = search["parts"]
    position = {row[0]: index for index, row in enumerate(parts)}

    def path(index: int) -> list[str]:
        out = []
        while index >= 0:
            out.insert(0, parts[index][0])
            index = parts[index][3]
        return out

    row = next(row for row in search["rows"] if row[0] == "Lagrange")
    assert row[1] == "Subgroup.card_dvd" and row[3] == "lagrange"
    assert path(row[2]) == ["region:Algebra & Number Theory", "Algebra", "Algebra/MathlibExt/part-01/groups"]
    assert parts[position["Algebra"]][2] == project_map.part_file("Algebra")



def test_relations_file_lists_each_results_uses_by_its_search_row() -> None:
    records, relations = _library()
    lagrange = "Algebra/MathlibExt/part-01/groups/lagrange"
    # A link in both the statement and the proof counts as a statement link; a loop and an unknown end are left out.
    relations += [("NumberTheory/euclid", lagrange, 1, 1), ("NumberTheory/euclid", "NumberTheory/euclid", 1, 0),
                  ("NumberTheory/euclid", "Nowhere/else", 1, 0)]
    files = project_map.build_project_map(records, relations)
    table = files["relations.json"]
    assert [row[0] for row in files["search.json"]["rows"]] == ["Cauchy", "Lagrange", "Abel summation", "Euclid"]
    assert table["statuses"] == ["can_prove", "fully_proved", "planned"]
    assert table["status"] == [0, 1, 2, 1]
    # Abel summation and Euclid use Lagrange in their statements; Cauchy uses it only in its proof.
    assert table["uses"] == [[], [], [1], [1]]
    assert table["proof"] == [[1], [], [], []]
    # Where the project tracks no Lean, cards name their kind: a code per row.
    assert "captions" not in table
    records[-1]["caption"] = "Theorem"
    untracked = project_map.build_project_map(records, relations, tracks_lean=False)["relations.json"]
    assert [untracked["captions"][code] for code in untracked["caption"]] == ["", "", "Theorem", ""]


def test_informal_links_are_listed_beside_the_relations_and_weigh_nothing() -> None:
    records, relations = _library()
    lagrange, cauchy = "Algebra/MathlibExt/part-01/groups/lagrange", "Algebra/MathlibExt/part-01/groups/cauchy"
    euclid, abel = "NumberTheory/euclid", "Analysis/WantedExt/series/abel"
    plain = project_map.build_project_map(records, relations)
    # Euclid informally uses Lagrange and Cauchy, in another part, and Abel uses Euclid. A repeat, a loop and an
    # unknown end are left out.
    informal = [
        (euclid, lagrange), (euclid, cauchy), (euclid, cauchy), (abel, euclid), (euclid, euclid), (euclid, "Nowhere"),
    ]
    files = project_map.build_project_map(records, relations, informal=informal)

    rows = [row[0] for row in files["search.json"]["rows"]]
    assert rows == ["Cauchy", "Lagrange", "Abel summation", "Euclid"]
    assert files["relations.json"]["informal"] == [[], [], [3], [0, 1]]
    groups = "Algebra/MathlibExt/part-01/groups"
    assert _part(files, groups)["informal_edges"] == [[euclid, cauchy], [euclid, lagrange]]
    assert _part(files, "NumberTheory")["informal_edges"] == [[abel, euclid], [euclid, cauchy], [euclid, lagrange]]
    # An informal end in another part is named under outside, as a boundary end is.
    assert [row[0] for row in _part(files, "NumberTheory")["outside"]] == [cauchy, lagrange, abel]
    # Nothing else moves: no weight, export, link or region edge, and no key where a part has no informal link.
    for name, payload in plain.items():
        if name == "relations.json":
            assert {**payload, "informal": files[name]["informal"]} == files[name]
        elif name.startswith("parts/"):
            for part, body in payload["parts"].items():
                after = dict(files[name]["parts"][part])
                after.pop("informal_edges", None)
                assert {key: value for key, value in after.items() if key != "outside"} == {
                    key: value for key, value in body.items() if key != "outside"}
        else:
            assert files[name] == payload
    assert "informal" not in plain["relations.json"]
    assert all("informal_edges" not in body for name, shard in plain.items() if name.startswith("parts/")
               for body in shard["parts"].values())


def test_search_and_relations_files_carry_one_digest_of_the_result_ids() -> None:
    records, relations = _library()
    files = project_map.build_project_map(records, relations)
    assert files["relations.json"]["rows_sha256"] == files["search.json"]["rows_sha256"]
    # A result more, or one renamed, is another build, even with the rows as many.
    more = project_map.build_project_map([*records, _result("NumberTheory/fermat", "NumberTheory", "Fermat")], relations)
    renamed = project_map.build_project_map(
        [dict(record, id="NumberTheory/euclid2") if record["id"] == "NumberTheory/euclid" else record for record in records],
        relations)
    assert len({build["relations.json"]["rows_sha256"] for build in (files, more, renamed)}) == 3


def test_records_from_view_turn_dependency_edges_into_user_used_relations() -> None:
    nodes = (
        ViewNode("roadmap", "Library", "scope", (), (("planned", 1),)),
        ViewNode("a", "A", "node", (), (("fully_proved", 1),), declaration="noncomputable def", status_key="fully_proved", lean="A.a",
                 complete=True),
        ViewNode("b", "B", "node", (), (("planned", 1),), status_key="planned"),
    )
    view = GraphView("full", "Library", nodes, (ViewEdge("a", "b", statement_count=1),))  # b depends on a
    records, relations = project_map.records_from_view(view, {"a": {"parent": "roadmap", "result": True}, "b": {"parent": "roadmap", "result": True}})
    assert relations == [("b", "a", 1, 0)]
    assert records[1] == {"id": "a", "kind": "node", "title": "A", "status": "fully_proved", "lean": "A.a", "caption": "Definition",
                          "parent": "roadmap", "result": True, "fully_proved": True}
    # The book's caption reaches the reading pane's row; a result that declares nothing has none.
    holder = _part(project_map.build_project_map(records, relations), "roadmap/~results")
    assert [row.get("caption") for row in holder["results"]] == ["Definition", None]
    # A part counts its results fully proved beside them (#856). Search-index entries do not say whether a result is
    # fully proved, so a map built from them counts none rather than a wrong number.
    assert (holder["part"]["fully_proved"], holder["part"]["results"]) == (1, 2)
    rebuilt = project_map.build_project_map(*_library())["index.json"]
    assert "fully_proved" not in rebuilt and all("fully_proved" not in region for region in rebuilt["regions"])


def test_records_carry_an_escaped_title_as_its_page_shows_it_in_the_form_the_map_reads_back() -> None:
    """Issue #727: the map showed `foo\\_bar` where the page's heading reads `foo_bar`. The map reads a title as
    Markdown, so a shown backslash, backtick or dollar stays escaped for it, and a formula title keeps its source."""
    titles = {"a": r"foo\_bar", "b": r"\*bold\*", "c": r"a\\b", "d": r"\$a\$", "e": r"\`x\` and y", "f": r"Cost \$5 for $x$", "g": "Plain"}
    nodes = (ViewNode("roadmap", "Library", "scope", (), (("planned", 1),)), *(
        ViewNode(key, title, "node", (), (("planned", 1),), status_key="planned", summary=f"{title}. More." if key == "a" else None)
        for key, title in titles.items()
    ))
    records, _ = project_map.records_from_view(GraphView("full", "Library", nodes, ()), {key: {"parent": "roadmap", "result": True} for key in titles})
    assert [record["title"] for record in records[1:]] == ["foo_bar", "*bold*", r"a\\b", r"\$a\$", r"\`x\` and y", r"Cost \$5 for $x$", "Plain"]
    assert records[1]["summary"] == "foo_bar. More."
    assert records[6]["reading_title"] == site_index._reading_label(r"Cost \$5 for $x$")


def test_page_escapes_its_links_and_title(tmp_path: Path) -> None:
    page = project_map.render_page(title='A "map" <b>', map_base="data/", routes="../dependencies/index.json",
                                   home="../", script="../javascripts/project-map.js", style="../stylesheets/project-map.css",
                                   mathjax="../javascripts/mathjax.js")
    assert "<title>A &quot;map&quot; &lt;b&gt; · map</title>" in page
    assert 'data-map="data/"' in page
    written = project_map.write_project_map(tmp_path, project_map.build_project_map(*_library()))
    assert tmp_path / "index.json" in written
    assert json.loads((tmp_path / "index.json").read_text(encoding="utf-8"))["schema"] == project_map.SCHEMA


def test_results_in_the_root_get_a_part_of_their_own() -> None:
    flat = [_scope("roadmap", None, "Library"), _result("roadmap/a", "roadmap", "A"), _result("roadmap/b", "roadmap", "B")]
    files = project_map.build_project_map(flat, [("roadmap/b", "roadmap/a", 1, 0)])
    # A flat roadmap is one region, named after the project, holding every result.
    regions = files["index.json"]["regions"]
    assert [(region["id"], region["title"], region["results"]) for region in regions] == [("roadmap/~results", "Library", 2)]
    assert [row["id"] for row in _part(files, "roadmap/~results")["results"]] == ["roadmap/a", "roadmap/b"]
    assert [row[0] for row in files["search.json"]["rows"]] == ["A", "B"]
    # Their ids don't extend the generated part's, so search keeps them whole.
    assert [row[3] for row in files["search.json"]["rows"]] == [["roadmap/a"], ["roadmap/b"]]
    # Beside chapters, the loose results are named for what they are.
    records, relations = _library()
    records.append(_result("roadmap/main", "roadmap", "Main theorem"))
    relations.append(("roadmap/main", "Analysis/WantedExt/series/abel", 1, 0))
    regions = {region["id"]: region for region in project_map.build_project_map(records, relations)["index.json"]["regions"]}
    assert regions["roadmap/~results"]["title"] == "Outside the chapters"
    assert regions["Analysis"]["api_total"] == 1


def test_generated_parts_never_take_an_authored_id() -> None:
    # Authored ids that look generated: a group under a wide part, and the root's own results.
    records = [_scope("roadmap", None, "Library"), _scope("Big", "roadmap", "Big subject"),
               _scope("Big/~1", "Big", "Authored topic", navigation="module"), _result("Big/~1/r", "Big/~1", "Authored result"),
               _scope("roadmap/~results", "roadmap", "Authored chapter"), _result("roadmap/~results/r", "roadmap/~results", "In it"),
               _result("roadmap/loose", "roadmap", "Loose result")]
    for index in range(40):
        records.append(_scope(f"Big/t{index:02d}", "Big", f"Topic {index:02d}", navigation="module"))
        records.append(_result(f"Big/t{index:02d}/r", f"Big/t{index:02d}", f"Result {index:02d}"))
    files = project_map.build_project_map(records, [("Big/t01/r", "Big/t00/r", 1, 0)])
    # The linked pair is the first group and the rest stand alone, reading first; the authored part sits in a group,
    # not in itself.
    assert [(child["id"], child["title"]) for child in _part(files, "Big")["children"]] == [
        ("Big/~2", "Big subject, 1 of 2"), ("Big/~1~", "Big subject, 2 of 2")]
    assert [step for step, _title in _part(files, "Big/~1")["path"]] == ["Big", "Big/~2", "Big/~2/~1", "Big/~1"]
    regions = {region["id"]: region["title"] for region in files["index.json"]["regions"]}
    assert regions == {"Big": "Big subject", "roadmap/~results": "Authored chapter", "roadmap/~results~": "Outside the chapters"}
    rows = {row[0]: row[3] for row in files["search.json"]["rows"]}
    assert rows["Loose result"] == ["roadmap/loose"] and rows["In it"] == "r"


def test_the_map_writes_only_files_render_can_guard() -> None:
    files = project_map.build_project_map(*_library())
    assert {f"{project_map.MAP_DIRECTORY}/{name}" for name in files} <= set(project_map.map_paths())
    assert len(project_map.map_paths()) == 3 + project_map.SHARDS


def test_a_view_without_one_root_gets_one() -> None:
    nodes = (ViewNode("a", "A", "node", (), (("fully_proved", 1),), status_key="fully_proved"),
             ViewNode("b", "B", "node", (), (("planned", 1),), status_key="planned"))
    view = GraphView("full", "Library", nodes, (ViewEdge("a", "b", statement_count=1),))
    records, relations = project_map.records_from_view(view, {})
    assert records[0] == {"id": "~roadmap", "kind": "scope", "title": "Library", "parent": None, "result": False}
    regions = project_map.build_project_map(records, relations)["index.json"]["regions"]
    assert [(region["title"], region["results"]) for region in regions] == [("Library", 2)]
    # Nor does the made-up root take an authored id.
    clash = GraphView("full", "Library", (*nodes, ViewNode("~roadmap", "Odd name", "node", (), (("planned", 1),))), view.edges)
    records, _relations = project_map.records_from_view(clash, {})
    assert records[0]["id"] == "~roadmap~" and {record["parent"] for record in records[1:]} == {"~roadmap~"}


def test_a_map_needs_exactly_one_root() -> None:
    with pytest.raises(ValueError, match="exactly one root"):
        project_map.build_project_map([_scope("a", None, "A"), _scope("b", None, "B")], [])


def test_a_blueprint_chapter_named_map_keeps_its_page(tmp_path: Path) -> None:
    from autoform_cli.scaffold import scaffold_project
    from autoform_cli.ui.render import render_site

    project = tmp_path / "project"
    scaffold_project(project, title="Map chapter")
    (project / "blueprint/map").mkdir()
    (project / "blueprint/map/README.md").write_text("# Maps\n\nCharts and atlases.\n", encoding="utf-8")
    render_site(project / "blueprint", project / "site-src")
    site = project / "site-src"
    # The chapter's page is the blueprint's; the whole-project map lives under dependencies/, which render owns.
    assert "# Maps\n\nCharts and atlases." in (site / "map/README.md").read_text(encoding="utf-8")
    assert not (site / "map/index.html").exists()
    assert (site / "dependencies/map/index.html").is_file() and (site / project_map.MAP_DIRECTORY / "index.json").is_file()


def test_search_table_keeps_where_old_addresses_lead_sorted_and_only_when_some_moved() -> None:
    moved = {"pages": {"Algebra/old/b": "NumberTheory/euclid", "Algebra/old/a": "Algebra/MathlibExt/part-01/groups/cauchy"},
             "folders": {"Analysis/series": "Analysis/WantedExt/series"}}
    search = project_map.build_project_map(*_library(), old_addresses=moved)["search.json"]
    assert search["moved"] == {"folders": {"Analysis/series": "Analysis/WantedExt/series"},
                               "pages": {"Algebra/old/a": "Algebra/MathlibExt/part-01/groups/cauchy",
                                         "Algebra/old/b": "NumberTheory/euclid"}}
    assert list(search["moved"]["pages"]) == ["Algebra/old/a", "Algebra/old/b"]
    # Nothing moved, or no table at all: search.json is as it was, with no key.
    for nothing in ({"folders": {}, "pages": {}}, {}, None):
        assert "moved" not in project_map.build_project_map(*_library(), old_addresses=nothing)["search.json"]
    assert project_map.build_project_map(*_library(), old_addresses={"folders": {}, "pages": {}}) == \
        project_map.build_project_map(*_library())


def test_a_level_too_wide_to_show_is_paged_by_its_parent_and_reported() -> None:
    records = [_scope("roadmap", None, "Library"), _scope("Big", "roadmap", "Big subject")]
    for index in range(40):
        records.append(_scope(f"Big/t{index:02d}", "Big", f"Topic {index:02d}", navigation="module"))
        records.append(_result(f"Big/t{index:02d}/r", f"Big/t{index:02d}", f"Result {index:02d}"))
    overwide: list[tuple[str, str, int]] = []
    files = project_map.build_project_map(records, [], overwide_out=overwide)
    # Forty unlinked topics: one standalone group, which would only repeat Big, so its two runs take its place.
    assert [(child["title"], child["grouped"], child["parts"]) for child in _part(files, "Big")["children"]] == [
        ("Big subject, 1 of 2", True, 20), ("Big subject, 2 of 2", True, 20)]
    assert overwide == [("Big", "Big subject", 40)]
    # No generated title names a member or a kind of section: they are the parent's pages.
    generated = [row[1] for row in files["search.json"]["parts"] if "~" in row[0]]
    assert generated == ["Big subject, 1 of 2", "Big subject, 2 of 2"]
    # A level that fits is not reported.
    fitting: list[tuple[str, str, int]] = []
    project_map.build_project_map(*_library(), overwide_out=fitting)
    assert fitting == []


def test_audit_counts_a_level_s_parts_as_the_map_lays_them_out() -> None:
    # Big holds 20 topics directly and 22 more through two transparent parts and a collection: 42 parts in the map,
    # which autoform_cli.map_levels counts from the folders alone, as audit and the graph batch read them.
    records = [_scope("roadmap", None, "Library"), _scope("Big", "roadmap", "Big subject"),
               _scope("Small", "roadmap", "Small subject")]
    for part, navigation, count in (("Big", None, 20), ("Big/p1", "transparent", 12), ("Big/p1/c", "collection", 4),
                                    ("Big/p2", "transparent", 6), ("Small", None, 3)):
        if part not in ("Big", "Small"):
            records.append(_scope(part, part.rsplit("/", 1)[0], part, navigation=navigation))
        for index in range(count):
            records.append(_scope(f"{part}/t{index:02d}", part, f"Topic {part} {index:02d}", navigation="module"))
            records.append(_result(f"{part}/t{index:02d}/r", f"{part}/t{index:02d}", f"Result {part} {index:02d}"))
    overwide: list[tuple[str, str, int]] = []
    project_map.build_project_map(records, [], overwide_out=overwide)
    scopes = [record for record in records if record["kind"] == "scope"]
    counted = map_levels.overwide({str(record["id"]): record["parent"] for record in scopes},
                                  {str(record["id"]): record.get("navigation") for record in scopes})
    assert overwide == [("Big", "Big subject", 42)]
    assert counted == {"Big": 42}
    # Folders given as a cycle, which no directory tree makes, are each read once, and the count ends.
    looped = {"x": "c", "a": "x", "b": "a", "c": "b"}
    assert map_levels.map_widths(looped, {"a": "transparent", "b": "transparent", "c": "collection"}) == {"x": 0}
