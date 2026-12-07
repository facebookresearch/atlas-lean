# A level-5 network that is not loosely tree-based

This page is about the weakest notion of tree-basedness for unrooted nonbinary phylogenetic networks. It asks whether every strictly nonbinary network has a spanning tree with the same leaf set, and how two-leaf networks can be tested for this.

**Setting.** An unrooted phylogenetic network on a finite leaf set $X$ is a connected graph with no degree-$2$ vertices whose degree-$1$ vertices (its *leaves*) are exactly $X$. A network is *strictly nonbinary* if it has a vertex of degree at least $4$. A *blob* is a maximal connected subgraph without cut-edges that is not a single vertex. A network has *level* $k$ if the largest number of edges that must be deleted from one of its blobs to make that blob a tree is $k$. A network $N$ on $X$ is *loosely tree-based* if it has a spanning tree whose leaf set is exactly $X$. A *Hamiltonian path* between two vertices is a path between them that passes through every vertex of the graph exactly once.

**Theorem.** In the unrooted nonbinary setting, some strictly nonbinary networks of level $5$ are not even loosely tree-based: a network on two leaves is loosely tree-based only if it has a Hamiltonian path between them.

## Sources

- Michael Hendriksen, "Tree-Based Unrooted Nonbinary Phylogenetic Networks", arXiv:1711.04935 (2017): Section 3, Example 3.4 (Figure 2). <https://doi.org/10.48550/arXiv.1711.04935> Published version: Mathematical Biosciences 302 (2018) 131–138, <https://doi.org/10.1016/j.mbs.2018.06.005>.
