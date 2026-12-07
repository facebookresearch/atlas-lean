# Construction of tree-based networks

This page is about unrooted nonbinary phylogenetic networks that are tree-based in the spanning-tree sense. It asks how such a network can be built from a phylogenetic tree by subdividing tree edges and adding new edges.

**Setting.** An unrooted phylogenetic network on a finite leaf set $X$ is a connected graph with no degree-$2$ vertices whose degree-$1$ vertices are exactly $X$; a phylogenetic tree is a network that is a tree. *Subdividing* an edge inserts a new degree-$2$ vertex (an *attachment point*). *Suppressing* a degree-$2$ vertex $z$ with edges $(v,z)$ and $(z,w)$ is the inverse operation: it deletes $z$ and adds the edge $(v,w)$. A network $N$ on $X$ is *tree-based* if it has a spanning tree $T$ with leaf set $X$ that contains every edge between two vertices of degree at least $4$ and whose degree-$2$ vertices all had degree $3$ in $N$.

**Theorem.** $N$ is tree-based if and only if it arises from a phylogenetic tree $T$ on $X$ by subdividing edges and adding edges between attachment points or between an attachment point and an original vertex of $T$, so that every attachment point ends with degree $3$.

## Expansion

Given a spanning tree $T$ with the stated properties, the edges of $N$ outside $T$ are exactly the added edges; suppressing the degree-$2$ vertices of $T$ recovers a phylogenetic tree whose subdivision points are the endpoints of added edges. The degree conditions record which endpoints may be original vertices: in a tree-based network one end of an added edge may be an original vertex of degree at least $3$, which then has degree at least $4$ in $N$. Conversely, building $N$ from a tree in this way leaves the subdivided tree as a spanning tree with the required properties.

## Sources

- Michael Hendriksen, "Tree-Based Unrooted Nonbinary Phylogenetic Networks", arXiv:1711.04935 (2017): Section 3, Theorem 3.2. <https://doi.org/10.48550/arXiv.1711.04935> Published version: Mathematical Biosciences 302 (2018) 131–138, <https://doi.org/10.1016/j.mbs.2018.06.005>.
