# ATLAS documentation

<a id="documentation"></a>

Start from what you want to do:

- **Use a result in your own Lean project:** [Using Atlas-Lean](using-atlas-lean.md).
- **Contribute** a statement, a proof, a graph page or a review:
  [Contributing](../CONTRIBUTING.md), then [Picking work](contributing/picking-work.md).
- **Work as an AI agent:** [AGENTS.md](../AGENTS.md).

People and agents follow the same rules. These guides hold them, and the
[skills](../.agents/skills/README.md) turn them into steps.

Three worked examples:

- [Why does one graph theory task come before another?](contributing/picking-work.md#which-areas-come-first)
- [What do I need to state a result, and what do I need only to prove it?](graph/README.md#pages-and-declarations)
- [How can a proof compile and still miss the point?](contributing/formalising.md#mathematical-faithfulness)

## The mathematics

- [Stating and proving a result](contributing/formalising.md): statement and proof tasks,
  and checking that a statement says what its source says.
- [Sources and credits](contributing/sources.md): citing, quoting and settling
  sources.
- [Code style](contributing/code-style.md): library roles, Lean style and
  copyright headers.

## The graph

- [The graph](graph/README.md): pages, declarations and their dependencies.
- [Pages](graph/pages.md): writing and searching pages, nodes still to expand,
  expanding a node, bringing in a source.
- [Cards](graph/cards.md): placing pages, library navigation, cards, moving a
  page and the move ledger.
- [Data](graph/data.md): which file owns what, what the tools own, the data
  files and counterparts.
- [Maintaining the graph](graph/maintaining.md): declarations sync, held and
  duplicate rows, Mathlib-credited pages, graph-sync batches, merges of the
  data files, branches from before they were split, rolling back.

## Contributing

- [The workflow](contributing/workflow.md): who acts at each step from task to merge,
  where its rules are, and the [`autoform` commands](contributing/workflow.md#commands).
- [Picking work](contributing/picking-work.md): finding a free task, claiming it, and the
  job list behind the picker.
- [Working on a PR](contributing/working.md): Lean and graph PRs, `Graph:` and `Place:`
  lines, public references, handing in and answering the review.
- [Reviewing](contributing/reviewing.md): claiming a review, what to check and how to
  post the verdict.

## Infrastructure

- [Work in progress](infra/work-in-progress.md): in-progress list, review
  claims, stages and labels.
- [GitHub CI](infra/github-ci.md): workflows and required checks.
- [Merging](infra/merging.md): [who may approve](infra/merging.md#who-may-approve) a PR and
  [what it needs to merge](infra/merging.md#how-prs-merge).
- [Version bumps](infra/version-bumps.md): moving Lean and its libraries.
- [What limits the pace](infra/scaling.md): shared files, reviews, builds,
  GitHub limits, and working safely.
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
- **Graph-sync batch:** PR syncing the wiki with merged Lean
  ([Graph-sync batches](graph/maintaining.md#graph-sync-batches)).
- **Wanted statement:** unproved or undefined Lean statement in
  [`WantedExt`](../library/WantedExt/README.md).
- **Taxonomy:** subject/field/topic placement map in `graph/taxonomy.json` and
  `graph/taxonomy/` (one file a module).
