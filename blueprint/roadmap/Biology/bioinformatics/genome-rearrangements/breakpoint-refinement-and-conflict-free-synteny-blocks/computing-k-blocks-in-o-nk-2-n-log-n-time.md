# Computing k-blocks in O(nk^2 + n log n) time

This page concerns the running time needed to compute all conflict-free $k$-blocks from a set of anchors between two genomes, when the chaining parameter $k$ is fixed.

**Anchors.** Given two genomes $G_r$ and $G_o$, an *anchor* is a pair of orthologous, non-overlapping markers, one in each genome, each marker in exactly one anchor. An anchor $a$ is described by its chromosomes, its ranks $a_r$, $a_o$ among markers on those chromosomes, and a relative orientation $\sigma_a \in \{+1,-1\}$, equal to $+1$ if the two markers have the same orientation and $-1$ otherwise. For anchors $a, b$ on the same chromosome pair,

$$d(a,b) = \max\bigl(|b_r - a_r|,\, |b_o - a_o|\bigr),$$

and $d(a,b) = \infty$ otherwise.

**Chaining graph.** For an integer $k \ge 1$ let $G_k$ be the directed graph on anchors with an arc $ab$ whenever $a_r < b_r$, $d(a,b) \le k$, and either $a_o < b_o$ with both orientations positive, or $a_o > b_o$ with both orientations negative.

**Conflicts.**

- Type I: arcs $ab$ and $cd$ in the same connected component of $G_k$ conflict if the markers of $a,b,c,d$ do not appear in the same order in both genomes.
- Type II: an arc $ab$ in component $C$ conflicts if some anchor $x$ whose marker lies between those of $a$ and $b$ in one genome belongs to a different component with at least $k$ vertices.

Let $H_k$ be the subgraph of $G_k$ keeping only non-conflicting arcs. A *$k$-block* is a connected component of $H_k$ with more than $k$ vertices.

**Proposition.** With $n$ anchors and fixed $k$, the $k$-blocks are computed in $O(nk^2 + n\log n)$ time: sorting gives the ranks, $G_k$ has at most $kn$ arcs, and each arc is checked for conflicts against at most $k$ other arcs or vertices.

## Expansion

Instead of resolving conflicts, an NP-hard problem in some formulations, conflicting arcs are discarded, which may shorten blocks. The shortened ends are recovered by the subsequent alignment-based refinement of the region between consecutive blocks.

## Sources

- C. Lemaitre, E. Tannier, C. Gautier, M.-F. Sagot, "Precise detection of rearrangement breakpoints in mammalian chromosomes", BMC Bioinformatics (2008), Methods, section Building the synteny blocks, paragraph on the polynomial-time computation of the blocks, <https://doi.org/10.1186/1471-2105-9-286>, PMCID PMC2443379.
