# CSD maps as successive arc contractions

This page concerns a connected surjective digraph (CSD) map $f:N\to N'$ between phylogenetic $X$-networks. It relates the map to the standard graph operation of contracting arcs, and asks whether $N'$ can be reached from $N$ by contractions alone, without deleting arcs.

**Setting.** For a finite taxon set $X$, an **$X$-network** $N=(V,A,r,X)$ is a rooted digraph (it has a unique vertex $r$ of indegree $0$, the root, from which every vertex is reached by a directed path) whose leaves (vertices of outdegree $0$) are identified bijectively with $X$ and in which every vertex has a directed path to a leaf. An **$X$-digraph map** $f:N\to N'$ between $X$-networks $N=(V,A,r,X)$ and $N'=(V',A',r',X)$ fixes the root and every leaf and sends each arc $(u,v)$ either to an arc $(f(u),f(v))$ of $N'$ or to a single vertex ($f(u)=f(v)$, the arc is collapsed). It is a **CSD map** (connected surjective digraph map) if it is surjective on vertices and arcs (every vertex of $N'$ is some $f(u)$, and every arc of $N'$ is $(f(u),f(v))$ for some arc $(u,v)$ of $N$) and every fiber $f^{-1}(v')=\{u\in V: f(u)=v'\}$ is connected in the underlying undirected graph $\mathrm{Und}(N)$. For a digraph $G$, $\mathrm{Und}(G)$ is the undirected graph on the vertices of $G$ with an edge $\{u,v\}$ for each arc $(u,v)$, and a set of vertices of $G$ is **connected** when the subgraph of $\mathrm{Und}(G)$ induced on it (those vertices and every edge with both ends among them) is connected.

**Contracting** an arc $(a,b)$ replaces $a$ and $b$ by one new vertex. This vertex receives every other arc into or out of $a$ or $b$, with its direction, and the arc $(a,b)$ (and $(b,a)$ if present) is deleted. The **successive contraction** of a set $B$ of arcs contracts the arcs of $B$ one at a time in some order, and each step contracts the image of the next arc of $B$ if that image is still an arc. Two $X$-networks are **$X$-isomorphic** when a bijection between their vertex sets fixes the root and every leaf, and $(u,v)$ is an arc exactly when its image is an arc.

**Theorem.** Let $f:N\to N'$ be a CSD map. There is a set $B$ of arcs of $N$ whose successive contraction yields a network $X$-isomorphic to $N'$.

## Expansion

The theorem follows by contracting, one at a time, arcs inside fibers. Connectivity of each fiber guarantees that a spanning tree of the fiber exists in $\mathrm{Und}(N)$, and its arcs can be contracted without creating new adjacencies. This yields the quotient by $\sim$, where $u\sim v$ when $f(u)=f(v)$, and that quotient is isomorphic to $N'$ by surjectivity on arcs.

## Sources

- Stephen J. Willson, "CSD Homomorphisms Between Phylogenetic Networks", arXiv (2010). Theorem 3.6. <https://doi.org/10.48550/arXiv.1005.2108>. Published version: IEEE/ACM Transactions on Computational Biology and Bioinformatics 9(4) (2012), 1128–1138, <https://doi.org/10.1109/tcbb.2012.52>; the locator refers to the arXiv version.
