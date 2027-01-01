# Contraction poset of X-cactuses

This page orders $X$-cactuses, the cactus-shaped phylogenetic networks on a taxon set $X$, by contracting edges and tiny cycles. It asks what structure the resulting order on isomorphism classes has: its grading, its least element, its covering steps and its maximal elements.

**Setting.** An *$X$-cactus* is a connected graph in which every edge lies in at most one cycle (a cactus), together with a labeling of vertices by a finite set $X$ of taxa such that every vertex of degree at most two carries at least one label. Here $|X|$ is the number of taxa. Two $X$-cactuses are *isomorphic* if a graph isomorphism between them sends the vertex labelled by each taxon to the vertex labelled by that taxon. A *leaf* is a vertex of degree one, and an *internal vertex* is a vertex that is not a leaf.

An $X$-cactus is *trivial* if its graph is a single vertex, *binary* if every internal vertex has degree $3$, and *phylogenetic* if its labelling is a bijection from $X$ onto its leaves. A cycle of length $3$ is *tiny*.

A *contraction* of a non-trivial $X$-cactus either contracts an edge not on a tiny cycle (identifying its ends and merging their labels) or replaces a tiny cycle by a single vertex carrying the union of its labels and adjacent to all former neighbours of the cycle. Below, $\mathcal N_1$ and $\mathcal N_2$ stand for any two $X$-cactuses.

**Theorem.** For $|X| \ge 2$, ordering isomorphism classes of $X$-cactuses by $\mathcal N_1 \le \mathcal N_2$ when $\mathcal N_1$ is obtained from $\mathcal N_2$ by a (possibly empty) sequence of contractions gives a graded poset whose unique minimum is the trivial $X$-cactus, whose coatom relations are single contractions, and whose maximal elements are the binary phylogenetic $X$-cactuses in which every internal vertex lies on a cycle.

## Remarks

The source's claims beyond the statement above. The order naturally extends the edge-contraction ordering on $X$-trees (Francis–Huber–Moulton–Wu, Introduction).

## Sources

- Andrew Francis, Katharina T. Huber, Vincent Moulton and Taoyang Wu, "Encoding and ordering X-cactuses", Advances in Applied Mathematics 142 (2023), 102414, <https://doi.org/10.1016/j.aam.2022.102414>; numbering as in arXiv:2109.03183: Introduction, Section 4, Theorem 4.1.
