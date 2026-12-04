# Labeled Ranked History

A **labeled ranked history** with `n` leaves `0, …, n - 1` and `m` sampling events: a rooted
binary genealogy of labeled leaves, sampled at `m` distinct times, with its `n + m - 1` change
points (`n - 1` coalescences and `m` sampling events, one event at each change point) totally
ordered in time but without branch lengths.

It is recorded by its lineages: `lineages[t]` is the set of lineages extant in the interval just
rootward of the change point `t`, each lineage given by the set of sampled leaves descending from
it. Change point `0` is the most recent sampling event, which samples a nonempty set of leaves as
single-leaf lineages; going rootward, each change point either merges two lineages (a
coalescence) or adds a nonempty set of not yet sampled leaves as single-leaf lineages (a sampling
event); the last change point `n + m - 2` is the root, above which one lineage holds all the
leaves. As the type fixes `n + m - 1` change points and the root holds all `n` leaves, `n - 1`
of them are coalescences and `m` are sampling events
(`LabeledRankedHistory.card_coalescences_and_samplings`).
