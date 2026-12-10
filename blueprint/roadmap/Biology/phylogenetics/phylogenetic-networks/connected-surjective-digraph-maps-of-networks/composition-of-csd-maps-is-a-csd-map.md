# Composition of CSD maps is a CSD map

This page concerns connected surjective digraph (CSD) maps between phylogenetic $X$-networks. It asks whether the class of CSD maps is closed when one map is applied after another.

**Setting.** For a finite taxon set $X$, an **$X$-network** $N=(V,A,r,X)$ is a rooted digraph (it has a unique vertex $r$ of indegree $0$, the root, from which every vertex is reached by a directed path) whose leaves (vertices of outdegree $0$) are identified bijectively with $X$ and in which every vertex has a directed path to a leaf. An **$X$-digraph map** $f:N\to N'$ between $X$-networks $N=(V,A,r,X)$ and $N'=(V',A',r',X)$ fixes the root and every leaf and sends each arc $(u,v)$ either to an arc $(f(u),f(v))$ of $N'$ or to a single vertex ($f(u)=f(v)$, the arc is collapsed). It is a **CSD map** (connected surjective digraph map) if it is surjective on vertices and arcs (every vertex of $N'$ is some $f(u)$, and every arc of $N'$ is $(f(u),f(v))$ for some arc $(u,v)$ of $N$) and every fiber $f^{-1}(v')=\{u\in V: f(u)=v'\}$ is connected in the underlying undirected graph $\mathrm{Und}(N)$. For a digraph $G$, $\mathrm{Und}(G)$ is the undirected graph on the vertices of $G$ with an edge $\{u,v\}$ for each arc $(u,v)$, and a set of vertices of $G$ is **connected** when the subgraph of $\mathrm{Und}(G)$ induced on it (those vertices and every edge with both ends among them) is connected. The composition of $f:N\to N'$ and $g:N'\to N''$ is the map $g\circ f:N\to N''$ with $(g\circ f)(u)=g(f(u))$.

**Theorem.** For $X$-networks $N$, $N'$ and $N''$, compositions of CSD maps are CSD maps: if $f:N\to N'$ and $g:N'\to N''$ are CSD maps, then so is $g\circ f:N\to N''$.

## Sources

- Stephen J. Willson, "CSD Homomorphisms Between Phylogenetic Networks", arXiv (2010). Theorem 3.4(c). <https://doi.org/10.48550/arXiv.1005.2108>. Published version: IEEE/ACM Transactions on Computational Biology and Bioinformatics 9(4) (2012), 1128–1138, <https://doi.org/10.1109/tcbb.2012.52>; the locator refers to the arXiv version.
