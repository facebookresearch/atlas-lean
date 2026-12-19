# Documentation

People start with [CONTRIBUTING.md](../CONTRIBUTING.md); agents start with
[AGENTS.md](../AGENTS.md) and the [skills](../.agents/skills/README.md).

## Contributing

- [The workflow](contributing/workflow.md): the steps from a task to its
  merge, who takes each, and where its rules are.
- [Picking work](contributing/picking-work.md): the job list, picking a task
  and claiming it.
- [Working on a pull request](contributing/working.md): Lean and graph pull
  requests, the `Graph:` and `Place:` lines, and public references; with
  [Lean and graph pull requests in detail](contributing/graph-in-pull-requests.md).
- [Code style](contributing/code-style.md): Lean style, citations and
  copyright headers.
- [Reviewing](contributing/reviewing.md): what a review checks.

## The graph

- [Graph rules](graph/rules.md): writing, placing and expanding pages.
- [Maintaining the graph](graph/maintaining.md): the declarations sync, held
  and duplicate rows, Mathlib-credited pages and graph-sync batches.
- [Cards](graph/cards.md): the graph's reading level.

## Infrastructure

- [Work in progress](infra/work-in-progress.md): who holds what and whose
  move it is: the in-progress list, review claims, stages and stage labels.
- [GitHub CI](infra/github-ci.md): the workflows and the required checks.
- [Merging](infra/merging.md): merge tasks, GitHub's merge queue and the
  maintainers' push, with the [merge checks](infra/merge-checks.md) that decide
  what lands.
- [Version bumps](infra/version-bumps.md) and
  [running ATLAS at scale](infra/scaling.md).
- The website: [web/README.md](../web/README.md).

## Using the library

- [Using Atlas-Lean](using-atlas-lean.md): depending on Atlas-Lean from your
  own Lean project, and building a checkout.

## Terms

- **Wiki**: the graph's pages and data
  ([which files](contributing/working.md#lean-pull-requests-and-graph-pull-requests)).
  A **page** states one result; a **planned page** has no Lean declaration
  linked to it; a **held page** is a planned page whose declaration is held
  back, for example because it does not say what the source says.
- **Article id** (`af_…`): a page's permanent name, by which pull requests
  and tasks refer to it.
- **Card**: a group of pages that readers navigate by: a concept with its
  basic facts, or a theorem with the lemmas that serve it
  ([cards](graph/cards.md)).
- **Task**: a statement to write in Lean or to prove, or a node of the graph
  to break down ([picking work](contributing/picking-work.md)).
- **Merge task**: a pull request opened from a `merge/<areas>/…` branch, under
  which its author lands approved pull requests in those areas of the
  repository, for a day at most ([merge tasks](infra/merging.md#merge-tasks)).
- **Graph-sync batch**: a pull request, made with
  `scripts/graph/graph_batch.py`, that brings the wiki in step with the Lean
  merged since the last one
  ([graph-sync batches](graph/maintaining.md#graph-sync-batches)).
- **Wanted statement**: a Lean statement whose proof or definition is still
  to be written, in [`WantedExt`](../library/WantedExt/README.md).
- **Taxonomy**: the subjects, fields and topics under which pages are filed,
  in `scripts/taxonomy.json`.
