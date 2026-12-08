# Picking tasks in detail

This page details [Picking a task](../../CONTRIBUTING.md#picking-a-task) in CONTRIBUTING.md.

## How the picker allocates

The picker targets 1/4 graph work across claiming PRs, not separately for
one caller. It replays the claiming PRs created since the inventories' commit
date, each PR once, in order of creation instant and then PR number, as a
**bounded feedback balance**. The selected domains choose which PRs enter:
those that take a selected task or node. A PR's category comes from the whole
inventories: a PR that claims any expansion node anywhere in the graph counts
as graph work, even with related formalization mentions or a node outside the
selected domains. Bulk mentions in one PR are still one unit. Starting from
0, each formalization PR adds 1 and each graph PR subtracts 3, and every
update is clamped to [-45, 45]; the picker selects graph when the balance is
at least 0, otherwise formalization. Older PRs still hold their tasks, but do not enter the balance.
`allocation` reports the balance, its bound, the full counts since the cutoff
(diagnostics only), the cutoff and the choice.

Fresh sequential claims go graph, formalization, formalization,
formalization. After a large all-formalization cohort, the clamp limits the
catch-up: with immediate visibility and no other arrivals, at most 16 graph
claims come first, and sequential claims then settle into the same rhythm
without recurring bursts. That is not a maximum streak for one caller:
formalization-only arrivals from others, simultaneous callers and claim
visibility lag can still give a caller consecutive graph turns or a longer run.
The same visible claims choose the same category for every `-n` and returned
alternative. This is not an atomic reservation or completed-work ledger;
simultaneous readers can overshoot and collide, and later feedback corrects
only the observed mix. Few claims cannot realize exactly 1/4; refreshes and
closed PRs change the replay. Existing work is not cancelled or relabeled.

Valid empty selected pools permit a reported fallback; an invalid empty input
task list is still refused. Missing, malformed or mismatched graph data stops
the picker. Publication checks that both pools are disjoint and requires the
graph list, so failure retains the previous consistent pair.

## Options

`--domain Biology` (or a field, `--domain Biology/population-genetics`, repeated
for several) selects node ids equal to that domain or below it after a slash,
without regard to case. `--type statement`, `proof`, `formalization` or `graph`
is for specifically assigned work; `formalization` gives the old statements
and proofs pool. Do not choose a type merely to evade the default allocation.
`--type all` and the legacy spelling `--graph` use the same allocation
as the default. **This changes `--graph`'s old behaviour:** it no longer
returns N formalization tasks plus N graph nodes. Use `--type graph` when you
are specifically assigned graph-only work. Matching uses the complete
inventories before filtering, so short-name ambiguity and taken tasks do not
change with these options.
`selection` and `graph.selection` report the selected pools' counts; global
counts still describe each full pool. Graph suggestions also remain in
`graph.next` for compatibility, but it is empty on an automatic formalization
turn. With another `--repo`, the default stays formalization-only; Atlas's
graph must not be matched against that repository's PRs.

## Which areas come first

[`blueprint/priorities.json`](../../blueprint/priorities.json) weighs the areas of
the graph so that ATLAS and [Tau Ceti](https://github.com/TauCetiProject/TauCetiRoadmap)
complement each other: 2 for an area ATLAS takes first, where Tau Ceti has
few or no roadmaps (applications, computer science, discrete mathematics,
probability), 1 as usual, and 0.5 for one it leaves for later, as Tau Ceti's
roadmaps already cover it. A weight belongs to a subject (`Combinatorics`) or
a field (`NumberTheory/zeta-l-functions`) of `scripts/taxonomy.json`, named as
its folder under `blueprint/roadmap/`, which starts the node ids of the tasks
under it; a field's weight overrides its subject's, and `default` gives the
others theirs.
The allocation chooses the work category first. Within formalization,
`next_task.py` lists the statements to write first, then the proofs; within
each phase, free tasks of higher weight come first, with ties in
`tasks.json`'s order. Graph tasks use the same weights, with ties in
`graph-tasks.json`'s order. `--priorities` reads another file or URL.
Tools that pick tasks their own way can call its `load_priorities` and
`priority`. The weights change by pull request, like the code.
