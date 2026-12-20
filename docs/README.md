# Documentation

People start at [CONTRIBUTING.md](../CONTRIBUTING.md); agents start at
[AGENTS.md](../AGENTS.md) and [skills](../.agents/skills/README.md), which
link the rule pages below.

## Contributing

- [The workflow](contributing/workflow.md): task-to-merge steps, roles and rule
  links.
- [Picking work](contributing/picking-work.md): job list, picking and claiming.
- [Working on a PR](contributing/working.md): Lean/graph PRs,
  `Graph:`/`Place:` lines, public references, handing in.
- [Sources and credits](contributing/sources.md): citing, quoting and settling
  sources.
- [Code style](contributing/code-style.md): library roles, Lean style and
  copyright headers.
- [Reviewing](contributing/reviewing.md): claiming and conducting reviews.

## The graph

- [Graph rules](graph/rules.md): writing, placing and expanding pages; the
  data files.
- [Maintaining the graph](graph/maintaining.md): declarations sync, held and
  duplicate rows, Mathlib-credited pages, graph-sync batches, rolling back the
  data files.
- [Cards](graph/cards.md): reader-facing groups of statement pages.

## Infrastructure

- [Work in progress](infra/work-in-progress.md): in-progress list, review
  claims, stages and labels.
- [GitHub CI](infra/github-ci.md): workflows and required checks.
- [Merging](infra/merging.md) and [merge checks](infra/merge-checks.md):
  approvers, merge tasks, merge queue and maintainers' push.
- [Version bumps](infra/version-bumps.md) and
  [running ATLAS at scale](infra/scaling.md).
- Website: [web/README.md](../web/README.md).

## Using the library

- [Using Atlas-Lean](using-atlas-lean.md): depending on Atlas-Lean and
  building a checkout.

## Terms

- **Wiki:** graph pages and data
  ([files](contributing/working.md#lean-pull-requests-and-graph-pull-requests)).
  A **page** states one result; a **planned page** links no Lean declaration; a
  **held page** holds its declaration back.
- **Article id** (`af_…`): permanent page name used by PRs and tasks.
- **Card:** reader-facing group of pages ([Cards](graph/cards.md)).
- **Task:** statement to write or prove, or graph node to expand
  ([Picking work](contributing/picking-work.md)).
- **Merge task:** area-holding PR for landing approved PRs
  ([Merge tasks](infra/merging.md#merge-tasks)).
- **Graph-sync batch:** PR syncing the wiki with merged Lean
  ([Graph-sync batches](graph/maintaining.md#graph-sync-batches)).
- **Wanted statement:** unproved or undefined Lean statement in
  [`WantedExt`](../library/WantedExt/README.md).
- **Taxonomy:** subject/field/topic placement map in `graph/taxonomy.json` and
  `graph/taxonomy/` (one file a module).
