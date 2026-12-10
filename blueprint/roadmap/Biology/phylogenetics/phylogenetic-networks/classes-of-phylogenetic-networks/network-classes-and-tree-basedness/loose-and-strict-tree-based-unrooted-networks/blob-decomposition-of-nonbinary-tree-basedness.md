# Blob decomposition of nonbinary tree-basedness

This page is about the three notions of tree-basedness for unrooted nonbinary phylogenetic networks. It asks whether each notion can be checked separately on the blobs of a network.

**Setting.** An unrooted phylogenetic network on a finite leaf set $X$ is a connected graph with no degree-$2$ vertices whose degree-$1$ vertices are exactly $X$. A *cut-edge* of $N$ is an edge $e$ such that $N-e$ is disconnected. A *blob* is a maximal connected subgraph without cut-edges that is not a single vertex. For a blob $B$ of $N$, the blob *with its pendant structure* is the network $B_N$: the union of $B$ and all cut-edges of $N$ incident with $B$, whose leaf set is the set of end vertices of these cut-edges that are not vertices of $B$. A network $N$ on $X$ is

1. *loosely tree-based* if it has a spanning tree whose leaf set is exactly $X$;
2. *tree-based* (also called *normally* tree-based) if it has a spanning tree $T$ with leaf set $X$ that contains every edge between two vertices of degree at least $4$ and whose degree-$2$ vertices all had degree $3$ in $N$;
3. *strictly tree-based* if it has a spanning tree with leaf set $X$ that contains every edge incident to a vertex of degree at least $4$.

**Proposition.** $N$ is loosely, normally or strictly tree-based if and only if each of its blobs, with its pendant structure, is respectively loosely, normally or strictly tree-based.

## Expansion

The blob decomposition works because spanning trees of $N$ restrict to spanning trees of each blob and can be glued along cut-edges.

## Sources

- Michael Hendriksen, "Tree-Based Unrooted Nonbinary Phylogenetic Networks", arXiv:1711.04935 (2017): Section 3, Proposition 3.5. <https://doi.org/10.48550/arXiv.1711.04935> Published version: Mathematical Biosciences 302 (2018) 131–138, <https://doi.org/10.1016/j.mbs.2018.06.005>.
