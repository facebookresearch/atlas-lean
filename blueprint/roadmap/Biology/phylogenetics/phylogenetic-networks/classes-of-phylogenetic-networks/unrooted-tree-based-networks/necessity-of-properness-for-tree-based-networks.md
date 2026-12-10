# Necessity of properness for tree-based networks

This page concerns what the cut-edges of a tree-based unrooted phylogenetic network look like, and which networks with only one leaf can be tree-based.

Let $X$ be a finite set with $|X| \ge 1$. An unrooted phylogenetic network $N$ on $X$ is a connected simple graph in which every vertex has degree $1$ or $3$ and the degree-$1$ vertices (leaves) are exactly $X$. $N$ is **tree-based** if it has a spanning tree whose leaf set is exactly $X$ (a *support tree*). A *cut-edge* of $N$ is an edge whose removal disconnects the graph. $N$ is **proper** if deleting any cut-edge splits $X$ into two non-empty parts.

**Lemma.** Every tree-based network is proper; a network on a single leaf $\{x\}$ is tree-based only if it is the single vertex $x$.

## Expansion

A cut-edge whose removal leaves a component with no leaf would force a blob piece $B_N$ (a blob $B$, that is a maximal subgraph without cut-edges that is not a single vertex, together with the cut-edges of $N$ incident to $B$) with a single leaf, which cannot be tree-based; by the blob decomposition, $N$ is then not tree-based.

## Sources

- A. Francis, K. T. Huber, V. Moulton, "Tree-based unrooted phylogenetic networks", *Bulletin of Mathematical Biology* (2018), Lemma 2 and Observation 1, <https://doi.org/10.1007/s11538-017-0381-3> (PMC5790869).
