# Level-2 networks: upward but not terminal planar

This page asks where level-2 rooted phylogenetic networks sit among the planarity classes. Level-2 networks are binary networks that become trees after deleting at most two arcs from each biconnected component. The page compares them with the upward planar and terminal planar classes.

**Definitions.** A *rooted phylogenetic network* on a finite set $X$ is an acyclic digraph with a single source $\rho$ (the root), sink set $X$, and no vertex of in-degree $1$ and out-degree $1$. It is *upward planar* if the digraph has a planar drawing, with no two arcs intersecting except at common endpoints, in which every arc points upward. It is *terminal planar* if it has a planar drawing with the root and all leaves on the outer (unbounded) face. Write $\mathcal{P}_u(X)$ and $\mathcal{P}_t(X)$ for the classes of upward planar and terminal planar networks on $X$. A network is *binary* if the root has out-degree $2$, the leaves have in-degree $1$, and every other vertex has either in-degree $1$ and out-degree $2$, or in-degree $2$ and out-degree $1$. A *biconnected component* is a maximal subgraph without a cut vertex, where a cut vertex is a vertex whose removal disconnects the graph. A binary network is *level-$k$* if it becomes a tree after deleting at most $k$ arcs from each biconnected component. $\mathcal{L}_k(X)$ is the class of level-$k$ networks on $X$.

**Theorem.** $\mathcal{L}_2(X) \subseteq \mathcal{P}_u(X)$ but $\mathcal{L}_2(X) \not\subseteq \mathcal{P}_t(X)$. In other words, every level-2 network on $X$ is upward planar, but some level-2 networks on $X$ are not terminal planar.

## Sources

- Vincent Moulton and Taoyang Wu, "Planar Rooted Phylogenetic Networks", *IEEE/ACM Transactions on Computational Biology and Bioinformatics* 20 (2023), 1289–1297, <https://doi.org/10.1109/tcbb.2022.3185670>. Preprint version: arXiv:2203.10156 (2022), Theorem 4.1(ii), <https://doi.org/10.48550/arXiv.2203.10156>.
