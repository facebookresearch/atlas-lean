# Degree-3 subgraphs lift along CSD maps

This page concerns a connected surjective digraph (CSD) map $f:N\to N'$ between phylogenetic $X$-networks. It asks which undirected subgraphs of the target $N'$ have homeomorphic copies in the source $N$.

**Setting.** For a finite taxon set $X$, an **$X$-network** $N=(V,A,r,X)$ is a rooted digraph (it has a unique vertex $r$ of indegree $0$, the root, from which every vertex is reached by a directed path) whose leaves (vertices of outdegree $0$) are identified bijectively with $X$ and in which every vertex has a directed path to a leaf. An **$X$-digraph map** $f:N\to N'$ between $X$-networks $N=(V,A,r,X)$ and $N'=(V',A',r',X)$ fixes the root and every leaf and sends each arc $(u,v)$ either to an arc $(f(u),f(v))$ of $N'$ or to a single vertex ($f(u)=f(v)$, the arc is collapsed). It is a **CSD map** (connected surjective digraph map) if it is surjective on vertices and arcs (every vertex of $N'$ is some $f(u)$, and every arc of $N'$ is $(f(u),f(v))$ for some arc $(u,v)$ of $N$) and every fiber $f^{-1}(v')=\{u\in V: f(u)=v'\}$ is connected in the underlying undirected graph $\mathrm{Und}(N)$. For a digraph $G$, $\mathrm{Und}(G)$ is the undirected graph on the vertices of $G$ with an edge $\{u,v\}$ for each arc $(u,v)$, and a set of vertices of $G$ is **connected** when the subgraph of $\mathrm{Und}(G)$ induced on it (those vertices and every edge with both ends among them) is connected.

The **total degree** of a vertex of an undirected graph is the number of edges that contain it. Two undirected graphs are **homeomorphic** if one is obtained from the other by a sequence of steps. Each step either inserts a vertex of total degree $2$ into an edge, or suppresses such a vertex by replacing it and its two edges with one edge.

**Theorem.** Let $f:N\to N'$ be a CSD map. If $U'$ is a subgraph of $\mathrm{Und}(N')$ with all total degrees at most $3$, then $\mathrm{Und}(N)$ contains a subgraph homeomorphic to $U'$.

## Expansion

A subgraph $U'$ of maximum degree $3$ lifts to a homeomorphic copy because at each vertex at most three branches meet inside a fiber tree (a tree inside the fiber of that vertex that joins the lifted edges), and this tree can be routed through a single branching point. With degree $4$ the fiber tree may split the vertex, which is why quartets survive but higher-degree structure need not.

## Sources

- Stephen J. Willson, "CSD Homomorphisms Between Phylogenetic Networks", arXiv (2010). Corollary 4.2. <https://doi.org/10.48550/arXiv.1005.2108>. Published version: IEEE/ACM Transactions on Computational Biology and Bioinformatics 9(4) (2012), 1128–1138, <https://doi.org/10.1109/tcbb.2012.52>; the locator refers to the arXiv version.
