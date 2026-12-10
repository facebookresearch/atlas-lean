# Strict hierarchy of planarity classes

This page compares four planarity classes of rooted phylogenetic networks on a fixed leaf set: planar, upward planar, terminal planar and outer planar networks. It asks how these classes are nested and whether each inclusion between them is proper.

**Definitions.** A *rooted phylogenetic network* on a finite set $X$ is an acyclic digraph with a single source $\rho$ (the root), sink set $X$, and no vertex of in-degree $1$ and out-degree $1$. It is *planar* if the digraph has a drawing in the plane in which no two arcs intersect except at common endpoints. It is *upward planar* if it has a planar drawing with every arc pointing upward. It is *outer planar* if it has a planar drawing with every vertex on the outer (unbounded) face. It is *terminal planar* if it has a planar drawing with the root and all leaves on the outer face. Write $\mathcal{P}_p(X)$, $\mathcal{P}_u(X)$, $\mathcal{P}_t(X)$, $\mathcal{P}_o(X)$ for the classes of planar, upward planar, terminal planar and outer planar networks on $X$. The relation $A \subsetneq B$ means that $A$ is a proper subset of $B$.

**Theorem.** For every $X$ with $|X| \ge 2$,

$$\mathcal{P}_o(X) \subsetneq \mathcal{P}_t(X) \subsetneq \mathcal{P}_u(X) \subsetneq \mathcal{P}_p(X).$$

## Sources

- Vincent Moulton and Taoyang Wu, "Planar Rooted Phylogenetic Networks", *IEEE/ACM Transactions on Computational Biology and Bioinformatics* 20 (2023), 1289–1297, <https://doi.org/10.1109/tcbb.2022.3185670>. Preprint version: arXiv:2203.10156 (2022), Theorem 3.2, <https://doi.org/10.48550/arXiv.2203.10156>.
