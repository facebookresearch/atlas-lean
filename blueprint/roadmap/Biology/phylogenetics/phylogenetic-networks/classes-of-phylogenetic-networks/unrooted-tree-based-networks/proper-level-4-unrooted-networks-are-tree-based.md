# Proper level-4 unrooted networks are tree-based

This page asks for which levels $k$ every proper level-$k$ unrooted phylogenetic network is tree-based, that is, has a spanning tree whose leaves are exactly the leaves of the network.

Let $X$ be a finite set with $|X| \ge 1$. An unrooted phylogenetic network $N$ on $X$ is a connected simple graph in which every vertex has degree $1$ or $3$ and the degree-$1$ vertices (leaves) are exactly $X$. $N$ is **tree-based** if it has a spanning tree whose leaf set is exactly $X$ (a *support tree*). A *cut-edge* of $N$ is an edge whose removal disconnects the graph, and $N$ is *simple* if every cut-edge has a single leaf on one side. A *blob* is a maximal subgraph without cut-edges that is not a single vertex; for an integer $k \ge 0$, $N$ is **level-$k$** if at most $k$ edges must be removed from each blob to obtain a tree, and it is *strictly* level-$k$ if it is level-$k$ but not level-$(k-1)$. $N$ is **proper** if deleting any cut-edge splits $X$ into two non-empty parts.

**Theorem.** Every proper level-$k$ network with $k \le 4$ is tree-based. The bound is sharp: for each $k \ge 5$ there are proper level-$k$ networks (indeed strictly level-$k$ ones) that are not tree-based.

## Expansion

It suffices to treat simple networks, because by the blob decomposition $N$ is tree-based when each piece $B_N$ (a blob $B$ with the cut-edges of $N$ incident to $B$) is, and each piece of a proper network has at least two leaves. Deleting a leaf and suppressing its neighbour preserves non-tree-basedness in reverse (if $N - x$, the network $N$ with leaf $x$ and its edge deleted and the resulting degree-$2$ vertex suppressed, is tree-based then so is $N$), so one reduces to simple level-$\le 4$ networks on two leaves $\{x,y\}$, where a support tree is a Hamiltonian path from $x$ to $y$. These are checked case by case from the finitely many cubic multigraphs underlying such blobs. A specific level-$5$ network on two leaves has no Hamiltonian $x$–$y$ path, and substituting it for a pendant edge in any level-$k$ network ($k \ge 5$) keeps the level while destroying tree-basedness.

## Sources

- A. Francis, K. T. Huber, V. Moulton, "Tree-based unrooted phylogenetic networks", *Bulletin of Mathematical Biology* (2018), Theorem 1 and Remark 1, <https://doi.org/10.1007/s11538-017-0381-3> (PMC5790869).
