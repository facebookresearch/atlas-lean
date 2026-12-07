# Distinct k-blocks give disjoint synteny blocks

This page concerns the synteny blocks built from conflict-free $k$-blocks of anchors between two genomes. It asks whether the genomic intervals of two different $k$-blocks can overlap in either genome.

**Anchors.** Given two genomes $G_r$ and $G_o$, an *anchor* is a pair of orthologous, non-overlapping markers, one in each genome, each marker in exactly one anchor. An anchor $a$ is described by its chromosomes, its ranks $a_r$, $a_o$ among markers on those chromosomes, and a relative orientation $\sigma_a \in \{+1,-1\}$, equal to $+1$ if the two markers have the same orientation and $-1$ otherwise. For anchors $a, b$ on the same chromosome pair,

$$d(a,b) = \max\bigl(|b_r - a_r|,\, |b_o - a_o|\bigr),$$

and $d(a,b) = \infty$ otherwise.

**Chaining graph.** For an integer $k \ge 1$ let $G_k$ be the directed graph on anchors with an arc $ab$ whenever $a_r < b_r$, $d(a,b) \le k$, and either $a_o < b_o$ with both orientations positive, or $a_o > b_o$ with both orientations negative.

**Conflicts.**

- Type I: arcs $ab$ and $cd$ in the same connected component of $G_k$ conflict if the markers of $a,b,c,d$ do not appear in the same order in both genomes.
- Type II: an arc $ab$ in component $C$ conflicts if some anchor $x$ whose marker lies between those of $a$ and $b$ in one genome belongs to a different component with at least $k$ vertices.

Let $H_k$ be the subgraph of $G_k$ keeping only non-conflicting arcs. A *$k$-block* is a connected component of $H_k$ with more than $k$ vertices. Its extreme genomic coordinates define a synteny block. This is a pair of intervals, one in $G_r$ and one in $G_o$, each given by a chromosome, a start point and an end point.

**Proposition.** Synteny blocks from distinct $k$-blocks never intersect, in either genome (no type II conflicts).

## Expansion

A single parameter $k$ serves both as the maximal gap for chaining (number of intervening out-of-order markers) and as the minimal block size. Using the same value prevents a block from lying inside another and prevents an irrelevant small block from breaking a large one. Non-overlap is what the subsequent alignment-based refinement of the region between consecutive blocks requires, since it aligns the sequence between two consecutive blocks with the sequences flanking their orthologues.

## Sources

- C. Lemaitre, E. Tannier, C. Gautier, M.-F. Sagot, "Precise detection of rearrangement breakpoints in mammalian chromosomes", BMC Bioinformatics (2008), Methods, section Building the synteny blocks, paragraph after the definition of k-blocks, <https://doi.org/10.1186/1471-2105-9-286>, PMCID PMC2443379.
