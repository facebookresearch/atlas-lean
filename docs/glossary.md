# Glossary

The words used in this repository and its guides, in plain terms. Where a word
comes with precise rules, its entry links to them.

- **Advisory check**: a check that reports but cannot stop a merge. Compare
  *required check*.
- **Agent**: an AI program that writes or reviews changes for the person who
  runs it.
- **Approval**: a review saying that a pull request can merge. ATLAS counts an
  approval only for the version the reviewer read, the *head*: a new push needs
  a new approval.
- **Article id**: the permanent name given to a wiki page, such as `af_…`, by
  which pull requests and tasks refer to it. A page that has none yet gets one
  before it moves ([cards.md](graph/cards.md)).
- **Base**: the version of `main` that a pull request is tested on top of and
  merged into.
- **Branch**: a separate line of commits in Git. Each pull request comes from
  one.
- **Build**: compiling the Lean code, which is how Lean checks every proof. A
  build from scratch compiles everything; other builds reuse a *cache*.
- **Bump**: moving ATLAS to new releases of Lean, Mathlib, CSLib and Physlib
  at once ([version-bumps.md](infra/version-bumps.md)).
- **Cache**: a saved copy of earlier build results, so that the next build
  redoes only what changed.
- **Card**: a group of wiki pages that readers navigate by: a concept with its
  basic facts, or a theorem with the lemmas that serve it ([cards.md](graph/cards.md)).
- **Change request**: a review that asks for changes before a pull request can
  merge.
- **Check**: an automatic test that runs on a pull request and passes or fails.
  See *required check* and *advisory check*.
- **CI**: short for *continuous integration*, the checks that run
  automatically on every change ([Checks](infra/checks.md)).
- **Claim**: a public sign that you are working on something, so that others
  steer around it: a draft pull request that names its tasks, or a `[Claim]`
  issue ([Claim the work you start](contributing/picking-work.md#claim-the-work-you-start)).
- **Code owner**: a person listed in [`.github/CODEOWNERS`](../.github/CODEOWNERS)
  for some files. GitHub requires a code owner's approval of every change to
  those files.
- **Commit**: one saved change in Git, named by a long code of letters and
  digits (its *SHA*).
- **Conflict**: two changes to the same lines, which Git cannot combine by
  itself, so that someone has to combine them by hand.
- **Declaration**: a named definition or theorem in Lean.
- **Draft**: a pull request marked as not ready for review yet. Opening one
  early claims the work.
- **Fork**: a copy of the repository under someone's own GitHub account, from
  which they can open pull requests.
- **Graph**: the network of mathematical statements in ATLAS and of how they
  depend on one another, which the website's dependency explorer shows. Its
  pages live in the *wiki*.
- **Graph pull request**: a pull request that changes the graph's pages or
  data, as opposed to a *Lean pull request*, which changes Lean code.
  [Lean pull requests and graph pull requests](contributing/working.md#lean-pull-requests-and-graph-pull-requests)
  and [Graph PRs](contributing/working.md#graph-prs) give the exact split and its
  exceptions.
- **Graph-sync batch**: the pull request a script makes every one or two hours
  to bring the wiki in step with the Lean merged since the last batch: among
  other things, it gives pages to the newly merged declarations that qualify
  for one, and places to new modules
  ([Graph-sync batches](graph/maintaining.md#graph-sync-batches)).
- **Head**: the latest commit of a pull request, the version that reviewers
  approve. CI's build on a pull request tests it combined with its *base*.
- **Held page**: a page whose Lean declaration is held back, for example
  because the declaration does not say what the source says. The page states
  the source's mathematics instead.
- **Lake**: Lean's build tool.
- **Lean**: the programming language and proof checker that ATLAS is written
  in.
- **`main`**: the official version of the project. Changes reach it through
  the maintainers' batches ([How PRs merge](infra/merging.md#how-prs-merge)).
- **Maintainer**: a person responsible for the repository, who can approve and
  merge changes and look after its settings.
- **Mathlib**: the community library of mathematics in Lean that ATLAS builds
  on. CSLib and Physlib are similar libraries for computer science and physics.
- **Merge**: adding a pull request's changes to `main`.
- **Merge group**: the combined version that the merge queue tests: `main`
  with one or more queued pull requests on top.
- **Merge queue**: GitHub's waiting line for `main`. It tests each queued pull
  request on top of `main` and of the pull requests ahead of it, and adds it
  only if the required checks pass. It is not used today
  ([GitHub's merge queue](infra/merging.md#githubs-merge-queue-not-used-today)).
- **Module**: one Lean file, seen as a unit that other files can import.
- **Page**: one entry of the wiki, usually stating one precise result.
- **Pins**: the exact versions of Lean and of its libraries that ATLAS uses,
  written in `lean-toolchain` and `lake-manifest.json`.
- **Planned page**: a page that states a result precisely but has no Lean
  declaration linked to it. Held pages count as planned pages.
- **Provenance**: the records of where code came from, kept in `provenance/`
  and [`docs/provenance/`](provenance/).
- **Pull request** (PR): a proposed change to `main`, with its discussion, its
  reviews and its checks.
- **Required check**: a check that must pass before a pull request can merge,
  which GitHub enforces ([Required checks](infra/checks.md#required-checks)).
- **Review**: reading a pull request and either approving it or asking for
  changes (the [review guide](contributing/reviewing.md)).
- **Site**: the [ATLAS website](https://facebookresearch.github.io/atlas-lean/),
  built from `main` every six hours.
- **Skill**: a written guide that tells an agent how to do one kind of work
  here, kept in `.agents/skills/` ([AGENTS.md](../AGENTS.md)).
- **Task**: a statement to write in Lean or to prove, listed in
  [`tasks.json`](https://facebookresearch.github.io/atlas-lean/tasks.json),
  or a node to break down, listed in
  [`graph-tasks.json`](https://facebookresearch.github.io/atlas-lean/graph-tasks.json)
  ([Picking a task](contributing/picking-work.md#picking-a-task)).
- **Taxonomy**: the subjects, fields and topics under which pages are filed,
  in `scripts/taxonomy.json`.
- **Wanted statement**: a statement in Lean whose proof, or whose definition, is
  deferred, kept in the `WantedExt` library. WantedExt holds target statements:
  established results awaiting Lean proofs, and open problems.
- **Wiki**: the graph's pages and data: everything under `blueprint/`, with
  `scripts/taxonomy.json`, `scripts/wiki-sync.json`, the card move ledger and
  `scripts/mathgraph-map.jsonl`
  ([Lean pull requests and graph pull requests](contributing/working.md#lean-pull-requests-and-graph-pull-requests)).
  The website is built from it.
- **Workflow**: an automatic job that GitHub runs when something happens
  ([Where the checks run](infra/checks.md#where-the-checks-run)).
