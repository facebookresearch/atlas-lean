# Blob decomposition for tree-based networks

This page concerns how tree-basedness of an unrooted phylogenetic network relates to the pieces obtained by cutting it at its cut-edges, that is, whether one can decide if a network has a support tree by looking at each blob separately.

Let $X$ be a finite set with $|X| \ge 1$. An unrooted phylogenetic network $N$ on $X$ is a connected simple graph in which every vertex has degree $1$ or $3$ and the degree-$1$ vertices (leaves) are exactly $X$. $N$ is **tree-based** if it has a spanning tree whose leaf set is exactly $X$ (a *support tree*). A *cut-edge* of $N$ is an edge whose removal disconnects the graph. A *blob* is a maximal subgraph without cut-edges that is not a single vertex. For a blob $B$, let $B_N$ be $B$ together with the cut-edges of $N$ incident to $B$; it is a network whose leaf set is the set of end vertices of these cut-edges that are not vertices of $B$.

**Proposition.** Let $N$ be an unrooted phylogenetic network on $X$. Then $N$ is tree-based if and only if $B_N$ is tree-based for every blob $B$.

## Expansion

Every cut-edge lies in every spanning tree, so a support tree restricts to a support tree of each $B_N$, and support trees of the pieces glue back together.

## Sources

- A. Francis, K. T. Huber, V. Moulton, "Tree-based unrooted phylogenetic networks", *Bulletin of Mathematical Biology* (2018), Proposition 1, <https://doi.org/10.1007/s11538-017-0381-3> (PMC5790869).
