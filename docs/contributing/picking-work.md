# Picking work

## Picking a task

Picking needs no build: the picker reads the task lists the site publishes
([Published data](#published-data)).

1. With no task or kind of work assigned, run
   `python3 scripts/graph/next_task.py` with a GitHub token in `GH_TOKEN`
   (`--json` for agents: the suggestions are in `next`). The `-n` suggestions
   are alternatives for one task of the category the picker chose: pick one.
2. Claim it at once with a draft pull request from its claim branch
   (`claim_branch`), naming its `claim_target`
   ([Claim the work you start](#claim-the-work-you-start)).

A row with `phase: graph` is a [graph task](#graph-tasks): use the
[graph skill](../../.agents/skills/atlas-graph-pr/SKILL.md), and never filter
it out as a non-Lean task.

## Claim the work you start

Claim a substantial piece of work before you start it, so that others steer
around it. First check that no open pull request or active `[Claim]` issue
covers it, and read the comments on its issue if it has one. `next_task.py`
skips the tasks that open pull requests name, and those of pull requests
merged since `tasks.json` was computed (its docstring gives the matching
rules), but it reads no issues. Then either:

- **Open a draft pull request** from the task's claim branch, which the
  picker gives as `claim_branch`: `claim/` and the article id for a
  formalization task (`claim/af_…`), and `claim/node-` and the first 24 hex
  digits of the SHA-256 of the node id for a graph task. Push an empty commit
  on top of `main` to that branch with
  `git push --force-with-lease=refs/heads/<branch>: <remote> HEAD:refs/heads/<branch>`,
  which fails if your repository already has the branch, and open the draft
  from it. Name each formalization task on a `Tasks: af_…` line and each
  graph task by its node-id `claim_target` on a `Nodes: …` line; add the
  node's annotation id too if your launch instructions ask for an `af_` id.
  If the work takes on an issue, comment there with a link to the draft. Mark
  the draft ready for review when done; if you stop, close it and say so on
  that issue.
- **Or open an issue** whose title starts with `[Claim]` and names the area,
  modules or task ids, for work that spans several pull requests. It is a
  claim while open and updated in the last 30 days: comment to renew it,
  close it to release it, and link it from each pull request that continues
  it.

A claim branch lets the picker check a task with one lookup instead of
reading every pull request (`--lookup`). It names one task: work that takes
several, or holds them, names them in its description, and `--lookup` counts
it only through a saved report (`--saved-claims`). The advisory
`claim branch` check warns when a draft that claims one task comes from
another branch. GitHub cannot move an open pull request to another branch:
close the draft and open it again from the right one while it is empty.

When two claims cover one task, the one active longer without a break keeps
it; a pull request that continues an active `[Claim]` issue counts from the
issue. Two forks can each hold a claim branch of one name: of their drafts,
the one with the lower number keeps the task, so look the branch up again
right after you open yours. If a draft that names a task you want has had no
push for a week, ask on it whether its author goes on. A pull request that
only cites a tracking issue, as proofs cite
[#6002](https://github.com/facebookresearch/atlas-lean/issues/6002), does not
take it on and leaves no comment there. A claim reserves nothing else: anyone
may still review, fix or improve merged code.

To update a branch that someone else may also push to, push a fast-forward of
the tip you fetched. To rewrite it, use
`git push --force-with-lease=<branch>:<tip you fetched> <remote> HEAD:<branch>`.

## Graph tasks

Graph tasks are the
[nodes still to expand](../graph/rules.md#nodes-still-to-expand). Their rows
have `phase: graph` and a node-id `claim_target`. Read the node's page and
annotation before you claim it, starting with its `## Expansion` section: an
imported page may only need a missing link
([Pages imported from mathgraph](../graph/maintaining.md#pages-imported-from-mathgraph));
other nodes follow [Expanding a node](../graph/rules.md#expanding-a-node).

## How the picker allocates

By default the picker chooses the category: it aims at one graph task in four
across all claiming pull requests, not per caller. It replays the pull
requests that claimed work since the task lists were computed, each counted
once, so sequential claims go graph, formalization, formalization,
formalization. With `--lookup` it replays the claim branches of the hundred
newest pull requests instead. `allocation` in its output gives the decision.
Keep the category it gives. It is not a reservation: callers at the same
moment can collide.

## Options

- `--domain Biology` (or `Biology/population-genetics`; repeat for several)
  keeps the tasks whose node id is that, or starts with it and a slash.
- `--type statement`, `proof`, `formalization` or `graph` is for work you were
  assigned; never use it to avoid the default allocation. `--type all` and
  `--graph` give the default allocation.
- `--priorities FILE_OR_URL` reads other weights.
- `--lookup` asks GitHub only about the candidates' claim branches, a
  hundred to a request and as far as the suggestions need, instead of
  reading every open and recently merged pull request; it needs a token.
  `--saved-claims FILE_OR_URL` adds what a saved `--json` report of a run
  without `--lookup` lists as taken: the claims that come from no claim
  branch. A fleet can save one such report now and then and let each agent
  pick with both.
- `--branch-check FILE` only says whether the pull request in `FILE`, a
  GitHub event, comes from the claim branch its description names.
- With another `--repo`, the picker lists formalization tasks only.

## Which areas come first

[`graph/priorities.json`](../../graph/priorities.json) weighs the
areas so that ATLAS and
[Tau Ceti](https://github.com/TauCetiProject/TauCetiRoadmap) complement each
other: 2 for an area ATLAS takes first (applications, computer science,
discrete mathematics, probability), 1 as usual, 0.5 for one that Tau Ceti's
roadmaps already cover. A weight belongs to a subject, field or subfield of
`scripts/taxonomy.json`, named by its folder under `graph/roadmap/`
(`Combinatorics`, `NumberTheory/zeta-l-functions`); the deepest folder with a
weight wins, and `default` covers the rest. Within formalization, statements
to write come before proofs; within each phase, and among graph tasks, higher
weights come first, with ties in the task list's order. Other tools can use
the script's `load_priorities` and `priority`. Weights change by pull request.

## Building a checkout

Proving a task needs a built checkout. ATLAS has no downloadable build today:
CI keeps its builds of `main` in GitHub Actions caches, which only workflows
can read. Fetch Mathlib's build, then build what you work on:

```sh
lake exe cache get               # Mathlib and its dependencies
lake build MathlibExt.Foo.Bar    # one module and what it imports
```

Lake compiles CSLib, Physlib and ATLAS's own modules from source, as far as
the target needs them. A full build (`lake build`, or `scripts/check.sh`) of a
fresh checkout takes hours; later builds recompile only what changed.

## Ways to help in detail

Details for CONTRIBUTING.md's
[Ways to help](../../CONTRIBUTING.md#ways-to-help):

- **Domain sense: check a page.** Compare it with its source and, if it links
  a Lean declaration, with that declaration
  ([Mathematical faithfulness](reviewing.md#mathematical-faithfulness) lists
  what to compare); a page with no Lean link is checked against its source
  alone. Search the open issues before you report a problem. The pull request
  that fixes it says `Closes #…`.
- **Domain sense: a `source-review` issue** names a source and the folders to
  start from. Add the source's central definitions and results that the graph
  lacks, check the existing pages against it, and propose the changes as pull
  requests. Where the issue and the [graph rules](../graph/rules.md) differ,
  follow the rules and say so in the pull request.
- **Direction: a target** gives a source for each result and says what must be
  on the site for the issue to close. Roadmaps for whole areas carry the
  [`community-roadmap`](https://github.com/facebookresearch/atlas-lean/labels/community-roadmap)
  label (from collaborators) or the
  [`tauceti-roadmap`](https://github.com/facebookresearch/atlas-lean/labels/tauceti-roadmap)
  label (to bring in from Tau Ceti).
- **Orchestration: skills.** Skills for ATLAS work, for agents and for
  people, go in `.agents/skills/`.

## Published data

The site publishes
[`tasks.json`](https://facebookresearch.github.io/atlas-lean/tasks.json)
(the ready tasks, which `autoform work list --json` writes on each `main`
build, with its commit),
[`graph-tasks.json`](https://facebookresearch.github.io/atlas-lean/graph-tasks.json)
(the nodes to break down, with the same commit) and
[`dependencies/index.json.gz`](https://facebookresearch.github.io/atlas-lean/dependencies/index.json.gz)
(every node of the dependency explorer, with its status and relations). They
are public; their formats can still change. The files that the index's
`data_url` values name, and Autoform's manifest `publication.json.gz`, are
gzipped too.
