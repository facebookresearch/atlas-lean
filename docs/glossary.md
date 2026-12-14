# Glossary

- **Advisory check**: a check that reports but cannot stop a merge.
- **Agent**: an AI program that writes or reviews changes for the person who
  runs it.
- **Approval**: a review saying that a pull request can merge. It counts only
  for the *head* the reviewer read: a new push needs a new approval.
- **Article id**: the permanent name of a wiki page, such as `af_…`, by which
  pull requests and tasks refer to it.
- **Base**: the version of `main` that a pull request is tested on and merged
  into.
- **Build**: compiling the Lean code, which is how Lean checks every proof.
- **Bump**: moving to new releases of Lean, Mathlib, CSLib and Physlib at once
  ([version-bumps.md](infra/version-bumps.md)).
- **Card**: a group of wiki pages that readers navigate by: a concept with its
  basic facts, or a theorem with the lemmas that serve it
  ([cards.md](graph/cards.md)).
- **Change request**: a review that asks for changes before a pull request can
  merge.
- **Check**: an automatic test that runs on a pull request and passes or
  fails.
- **CI**: continuous integration, the checks that run automatically on every
  change ([Checks](infra/checks.md)).
- **Claim**: a public sign that you are working on something: a draft pull
  request that names its tasks, or a `[Claim]` issue
  ([Claim the work you start](contributing/picking-work.md#claim-the-work-you-start)).
- **Claim branch**: the branch that a claim's draft comes from, `claim/af_…`
  for a statement or a proof and `claim/node-…` for a node to expand, by
  which the picker finds the claim.
- **Code owner**: a person listed in
  [`.github/CODEOWNERS`](../.github/CODEOWNERS) for some files, whose
  approval GitHub requires for every change to them.
- **Declaration**: a named definition or theorem in Lean.
- **Draft**: a pull request not yet ready for review. Opening one early claims
  the work.
- **Graph**: the network of statements in ATLAS and of how they depend on one
  another, which the website's dependency explorer shows. Its pages live in
  the *wiki*.
- **Graph pull request**: a pull request that changes the wiki, as opposed to
  a *Lean pull request*, which changes Lean code
  ([Lean pull requests and graph pull requests](contributing/working.md#lean-pull-requests-and-graph-pull-requests)).
- **Graph-sync batch**: the pull request a script makes every one or two hours
  to bring the wiki in step with the Lean merged since the last batch
  ([Graph-sync batches](graph/maintaining.md#graph-sync-batches)).
- **Head**: the latest commit of a pull request, the version that reviewers
  approve. CI tests it combined with its *base*.
- **Held page**: a page whose Lean declaration is held back, for example
  because it does not say what the source says. The page states the source's
  mathematics instead.
- **Lake**: Lean's build tool.
- **Lean**: the programming language and proof checker that ATLAS is written
  in.
- **`main`**: the official version of the project
  ([How PRs merge](infra/merging.md#how-prs-merge)).
- **Maintainer**: a person who can approve and merge changes and looks after
  the repository's settings.
- **Mathlib**: the community library of mathematics in Lean that ATLAS builds
  on. CSLib and Physlib are similar libraries for computer science and
  physics.
- **Merge**: adding a pull request's changes to `main`.
- **Merge group**: what the merge queue tests: `main` with one or more queued
  pull requests on top.
- **Merge queue**: GitHub's waiting line for `main`, which adds a pull request
  only if its merge group passes the required checks. It is not used today
  ([GitHub's merge queue](infra/merging.md#githubs-merge-queue-not-used-today)).
- **Module**: one Lean file, as a unit that other files can import.
- **Page**: one entry of the wiki, usually stating one precise result.
- **Pins**: the exact versions of Lean and its libraries that ATLAS uses, in
  `lean-toolchain` and `lake-manifest.json`.
- **Planned page**: a page that states a result precisely but has no Lean
  declaration linked to it. Held pages count as planned pages.
- **Pull request** (PR): a proposed change to `main`, with its discussion, its
  reviews and its checks.
- **Required check**: a check that must pass before a pull request can merge
  ([Required checks](infra/checks.md#required-checks)).
- **Review**: reading a pull request and approving it or asking for changes
  ([review guide](contributing/reviewing.md)).
- **Site**: the [ATLAS website](https://facebookresearch.github.io/atlas-lean/),
  built from `main` every six hours.
- **Skill**: a written guide that tells an agent how to do one kind of work
  here, in `.agents/skills/`.
- **Task**: a statement to write in Lean or to prove, listed in
  `work/tasks.jsonl`, or a node to break down, listed in
  `work/graph-tasks.jsonl`
  ([Picking a task](contributing/picking-work.md#picking-a-task)).
- **Taxonomy**: the subjects, fields and topics under which pages are filed,
  in `scripts/taxonomy.json`.
- **Wanted statement**: a Lean statement whose proof or definition is
  deferred, in the `WantedExt` library.
- **Wiki**: the graph's pages and data
  ([which files](contributing/working.md#lean-pull-requests-and-graph-pull-requests)).
  The website is built from it.
- **Workflow**: an automatic job that GitHub runs when something happens
  ([Where the checks run](infra/checks.md#where-the-checks-run)).
