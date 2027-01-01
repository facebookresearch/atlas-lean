# Conflict-free k-blocks of synteny

**Anchors.** Given two genomes $G_r$ and $G_o$, an *anchor* is a pair of orthologous, non-overlapping markers, one in each genome, each marker in exactly one anchor. The set of anchors is finite. An anchor $a$ is described by its chromosomes, its ranks $a_r$, $a_o$ among markers on those chromosomes, and a relative orientation $\sigma_a \in \{+1,-1\}$. For anchors $a, b$ on the same chromosome pair,

$$d(a,b) = \max\bigl(|b_r - a_r|,\, |b_o - a_o|\bigr),$$

and $d(a,b) = \infty$ otherwise.

**Chaining graph.** For an integer $k \ge 1$ let $G_k$ be the directed graph on anchors with an arc $ab$ whenever $a_r < b_r$, $d(a,b) \le k$, and either $a_o < b_o$ with both orientations positive, or $a_o > b_o$ with both orientations negative.

**Conflicts.** Ignore arc directions when forming connected components. Both conflict tests use the original graph $G_k$. For each anchor $x$, put $u_x = \sigma_x x_o$. Comparing these signed ranks reverses the order in $G_o$ for negatively oriented components. Two anchors $x,y$ agree in order if both $x_r < y_r \iff u_x < u_y$ and $y_r < x_r \iff u_y < u_x$ hold.

- Type I: an arc $ab$ conflicts if there is an arc $cd$ in the same component and some $x \in \{a,b\}$ and $y \in \{c,d\}$ do not agree in order.
- Type II: an arc $ab$ in component $C$ conflicts if some anchor $x$ whose marker lies strictly between those of $a$ and $b$ on the same chromosome in either genome belongs to a different component with at least $k$ vertices.

Delete all conflicting arcs simultaneously, keeping all anchors, to obtain $H_k$. A *$k$-block* is a connected component of $H_k$ with more than $k$ vertices.

## Remarks

The source's claims beyond the statement above.

1. The [extreme genomic coordinates](mem-span-iff.md) of a $k$-block define its synteny block. See [disjoint physical spans](disjoint-span.md) and [disjoint rank spans](disjoint-rank-span.md).
2. See [marker order within a block](block-order.md), [uniqueness of the end anchors](exists-unique-end.md) and [orthologous ends](end-other.md).
3. For $n$ anchors and fixed $k$, Lemaitre, Tannier, Gautier and Sagot (2008, Methods: building the synteny blocks, complexity paragraph) give a running time of $O(nk^2 + n\log n)$ for finding the $k$-blocks. Sorting determines the ranks. The graph $G_k$ has at most $kn$ arcs, and the conflict test for each arc examines at most $k$ other arcs or vertices.

## Sources

- C. Lemaitre, E. Tannier, C. Gautier, M.-F. Sagot, "Precise detection of rearrangement breakpoints in mammalian chromosomes", BMC Bioinformatics (2008), Methods: building the synteny blocks (description, conflicts of types I and II, Figs. 2–3, complexity), <https://doi.org/10.1186/1471-2105-9-286>, PMCID PMC2443379.
