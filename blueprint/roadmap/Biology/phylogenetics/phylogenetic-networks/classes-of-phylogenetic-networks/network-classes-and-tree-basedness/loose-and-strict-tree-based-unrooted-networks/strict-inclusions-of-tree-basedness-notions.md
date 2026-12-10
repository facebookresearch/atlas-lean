# Strict inclusions of tree-basedness notions

This page is about three notions of tree-basedness for unrooted nonbinary phylogenetic networks, which form a chain of classes. It asks whether these three classes are really different from each other.

**Setting.** An unrooted phylogenetic network on a finite leaf set $X$ is a connected graph with no degree-$2$ vertices whose degree-$1$ vertices are exactly $X$. A network $N$ on $X$ is

1. *loosely tree-based* if it has a spanning tree whose leaf set is exactly $X$;
2. *tree-based* if it has a spanning tree $T$ with leaf set $X$ that contains every edge between two vertices of degree at least $4$ and whose degree-$2$ vertices all had degree $3$ in $N$;
3. *strictly tree-based* if it has a spanning tree with leaf set $X$ that contains every edge incident to a vertex of degree at least $4$.

Strictly tree-based implies tree-based, which implies loosely tree-based.

**Theorem.** The inclusions are strict: some loosely tree-based network is not tree-based, and some tree-based network is not strictly tree-based.

## Sources

- Michael Hendriksen, "Tree-Based Unrooted Nonbinary Phylogenetic Networks", arXiv:1711.04935 (2017): Section 3, Figure 1 and its caption (after Definition 3.1). <https://doi.org/10.48550/arXiv.1711.04935> Published version: Mathematical Biosciences 302 (2018) 131–138, <https://doi.org/10.1016/j.mbs.2018.06.005>.
