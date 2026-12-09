# Linear-time planarity testing for networks

This page concerns the running time needed to decide whether a rooted phylogenetic network is planar, upward planar, outer planar or terminal planar. It also covers the time needed to produce a drawing that has the property in question.

**Definitions.** A *rooted phylogenetic network* on a finite set $X$ is an acyclic digraph with a single source $\rho$ (the root), sink set $X$, and no vertex of in-degree $1$ and out-degree $1$. It is *planar* if the digraph has a drawing in the plane in which no two arcs intersect except at common endpoints. It is *upward planar* if it has a planar drawing with every arc pointing upward. It is *outer planar* if it has a planar drawing with every vertex on the outer (unbounded) face. It is *terminal planar* if it has a planar drawing with the root and all leaves on the outer face. A *corresponding drawing* is a planar drawing that has the property being tested.

**Theorem.** Consider the four properties of a rooted phylogenetic network $N$ on $X$: planar, upward planar, outer planar and terminal planar. Each of the four properties can be decided, and a corresponding drawing produced, in $O(m)$ time for a network with $m$ vertices.

## Sources

- Vincent Moulton and Taoyang Wu, "Planar Rooted Phylogenetic Networks", *IEEE/ACM Transactions on Computational Biology and Bioinformatics* 20 (2023), 1289–1297, <https://doi.org/10.1109/tcbb.2022.3185670>. Preprint version: arXiv:2203.10156 (2022), Theorem 3.3, <https://doi.org/10.48550/arXiv.2203.10156>.
