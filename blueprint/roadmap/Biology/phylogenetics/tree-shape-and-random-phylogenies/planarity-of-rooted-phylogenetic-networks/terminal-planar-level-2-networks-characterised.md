# Terminal planar level-2 networks characterised

This page asks when a level-2 rooted phylogenetic network can be drawn in the plane with its root and all leaves on the outer face. It relates that property to outer planarity and to a forbidden structure in the network's underlying undirected graph.

**Definitions.** A *rooted phylogenetic network* on a finite set $X$ is an acyclic digraph with a single source $\rho$ (the root), sink set $X$, and no vertex of in-degree $1$ and out-degree $1$. It is *outer planar* if the digraph has a planar drawing, with no two arcs intersecting except at common endpoints, in which every vertex lies on the outer (unbounded) face. It is *terminal planar* if it has a planar drawing with the root and all leaves on the outer face. A network is *binary* if the root has out-degree $2$, the leaves have in-degree $1$, and every other vertex has either in-degree $1$ and out-degree $2$, or in-degree $2$ and out-degree $1$. A *biconnected component* is a maximal subgraph without a cut vertex, where a cut vertex is a vertex whose removal disconnects the graph. A binary network is *level-2* if it becomes a tree after deleting at most $2$ arcs from each biconnected component.

The *underlying undirected graph* $U(N)$ is obtained from $N$ by forgetting the directions of its arcs. A *subdivision* of a graph $G$ is obtained by replacing each edge of $G$ with a path between its ends, so that no such path has an inner vertex on another path or in $G$. $K_{2,3}$ is the complete bipartite graph in which each of $2$ vertices is joined to each of $3$ other vertices.

**Theorem.** For a level-2 network $N$ the following are equivalent: $N$ is terminal planar; $N$ is outer planar; the underlying undirected graph $U(N)$ contains no subdivision of $K_{2,3}$.

## Sources

- Vincent Moulton and Taoyang Wu, "Planar Rooted Phylogenetic Networks", *IEEE/ACM Transactions on Computational Biology and Bioinformatics* 20 (2023), 1289–1297, <https://doi.org/10.1109/tcbb.2022.3185670>. Preprint version: arXiv:2203.10156 (2022), Theorem 4.2, <https://doi.org/10.48550/arXiv.2203.10156>.
