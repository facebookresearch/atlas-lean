# Construction of strictly tree-based networks

This page is about unrooted nonbinary phylogenetic networks that are strictly tree-based in the spanning-tree sense. It asks how such a network can be built from a phylogenetic tree by subdividing tree edges and adding new edges.

**Setting.** An unrooted phylogenetic network on a finite leaf set $X$ is a connected graph with no degree-$2$ vertices whose degree-$1$ vertices are exactly $X$; a phylogenetic tree is a network that is a tree. *Subdividing* an edge inserts a new degree-$2$ vertex (an *attachment point*). A network $N$ on $X$ is *strictly tree-based* if it has a spanning tree with leaf set $X$ that contains every edge incident to a vertex of degree at least $4$.

**Theorem.** $N$ is strictly tree-based if and only if it arises from a tree $T$ by subdividing edges and adding edges only between attachment points, each attachment point ending with degree $3$.

## Expansion

Given a spanning tree with the stated properties, the edges of $N$ outside it are exactly the added edges. In a strictly tree-based network every added edge has both ends at new attachment points. Conversely, building $N$ from a tree in this way leaves the subdivided tree as a spanning tree with the required properties.

## Sources

- Michael Hendriksen, "Tree-Based Unrooted Nonbinary Phylogenetic Networks", arXiv:1711.04935 (2017): Section 3, Theorem 3.3. <https://doi.org/10.48550/arXiv.1711.04935> Published version: Mathematical Biosciences 302 (2018) 131–138, <https://doi.org/10.1016/j.mbs.2018.06.005>.
