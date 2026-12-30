# Forked read graph and its covering program

An RNA virus persists in a host as a cloud of closely related variants (quasispecies). Reconstructing full-length variants and their frequencies from overlapping amplicon reads can be posed as covering a staged read graph with few unsplittable source–sink flows, one commodity per variant.

**Reads and paths.** Take $m$ [amplicons](../amplicon.md) over an alphabet with
decidable equality. The [read graph](../read-graph.md) has a source, a sink and
[one vertex per distinct read in each amplicon](../read-vertex.md),
[weighted](../weight.md) by its [frequency](../read-frequency.md) there. Arcs run
from the source to every first-stage read and from every last-stage read to the sink.
Between consecutive amplicons they join [reads that agree](../precedes.md) over the [overlap length](../overlap-length.md).
For $m \ge 1$ [overlapping amplicons](../is-overlapping.md), a word whose window in each
amplicon is one of its reads [gives a source–sink path](../is-path-between-variant-path.md).

**Forks.** For each consecutive pair, the [overlap words](../block-keys.md)
[partition the arcs](../is-biclique-partition-blocks.md) into vertex-disjoint
[bipartite cliques](../is-bipartite-clique.md). For a block with $p$ and $q$ reads
on its two sides, the [forked graph](../forked-graph.md) replaces the
[$pq$ arcs](../card-read-graph-adj-block.md) with a fork having
[$p$ incoming](../card-forked-graph-into-fork.md) and
[$q$ outgoing arcs](../card-forked-graph-out-of-fork.md). Each arc
[advances one stage](../forked-graph-stage.md) in the [range from $0$ to $2m$](../stage-le.md).
Erasing forks gives a [bijection of source–sink paths](../bij-on-erase-forks.md).

**Covering.** Flows and frequencies take values in a linearly ordered field.
The [demand](../forked-demand.md) on each arc incident to a fork is the frequency
of its read endpoint; source and sink arcs have demand zero. For $k$ commodities, the
[constraints](../is-covering.md) require total flow on each arc to be at least its demand
and each commodity to conserve flow away from the source and sink. Each commodity's flow
on each arc lies in $[0,1]$ and is bounded above by a binary indicator, with at most one
outgoing indicator set per vertex and commodity. An [optimal solution](../is-optimal-covering.md)
minimizes [total source outflow](../cover-cost.md) among feasible solutions.

In a feasible solution on the forked graph, [each commodity](../forked-eq-zero-or-eq-path-flow.md)
is zero or carries a [flow of constant value](../path-flow.md) $0 < c \le 1$ along
one simple source–sink path. For each read-graph arc from a read $u$ to a read $v$,
[total outflow at $u$ and total inflow at $v$](../read-frequency-le.md) are at least
their respective read frequencies. A commodity's [estimated variant frequency](../variant-frequency.md)
is its source outflow divided by total source outflow, or zero if the total is zero.

## Sources

- P. Skums, N. Mancuso, A. Artyomenko, B. Tork, I. Mandoiu, Y. Khudyakov, A. Zelikovsky, "Reconstruction of viral population structure from next-generation sequencing data using multicommodity flows", BMC Bioinformatics 14 (Suppl 9) (2013) S2, Methods ("AmpMCF algorithm"), Lemma 1, Problem 1 and Eqs. 1–9, <https://doi.org/10.1186/1471-2105-14-S9-S2>, PMCID PMC3698000.
