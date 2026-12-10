# Level-3 networks: planar but not upward planar

This page asks where level-3 rooted phylogenetic networks sit among the planarity classes. Level-3 networks are binary networks that become trees after deleting at most three arcs from each biconnected component. The page compares them with the planar and upward planar classes.

**Definitions.** A *rooted phylogenetic network* on a finite set $X$ is an acyclic digraph with a single source $\rho$ (the root), sink set $X$, and no vertex of in-degree $1$ and out-degree $1$. It is *planar* if the digraph has a drawing in the plane in which no two arcs intersect except at common endpoints. It is *upward planar* if it has such a planar drawing with every arc pointing upward. Write $\mathcal{P}_p(X)$ and $\mathcal{P}_u(X)$ for the classes of planar and upward planar networks on $X$. A network is *binary* if the root has out-degree $2$, the leaves have in-degree $1$, and every other vertex has either in-degree $1$ and out-degree $2$, or in-degree $2$ and out-degree $1$. A *biconnected component* is a maximal subgraph without a cut vertex, where a cut vertex is a vertex whose removal disconnects the graph. A binary network is *level-$k$* if it becomes a tree after deleting at most $k$ arcs from each biconnected component. $\mathcal{L}_k(X)$ is the class of level-$k$ networks on $X$.

**Theorem.** $\mathcal{L}_3(X) \subseteq \mathcal{P}_p(X)$ but $\mathcal{L}_3(X) \not\subseteq \mathcal{P}_u(X)$. In other words, every level-3 network on $X$ is planar, but some level-3 networks on $X$ are not upward planar.

## Sources

- Vincent Moulton and Taoyang Wu, "Planar Rooted Phylogenetic Networks", *IEEE/ACM Transactions on Computational Biology and Bioinformatics* 20 (2023), 1289–1297, <https://doi.org/10.1109/tcbb.2022.3185670>. Preprint version: arXiv:2203.10156 (2022), Theorem 4.1(iii), <https://doi.org/10.48550/arXiv.2203.10156>.
