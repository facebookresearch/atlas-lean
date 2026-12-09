# Completion criterion for terminal planarity

This page relates two drawing properties of a rooted phylogenetic network. The first is having the root and all leaves on the outer face of a planar drawing. The second is admitting an upward planar drawing once every leaf is joined to one new common sink.

**Definitions.** A *rooted phylogenetic network* on a finite set $X$ is an acyclic digraph with a single source $\rho$ (the root), sink set $X$, and no vertex of in-degree $1$ and out-degree $1$. It is *planar* if the digraph has a drawing in the plane in which no two arcs intersect except at common endpoints. It is *upward planar* if it has a planar drawing with every arc pointing upward. It is *terminal planar* if it has a planar drawing with the root and all leaves on the outer (unbounded) face. The *completion* $N^*$ of a network $N$ on $X$ adds one new vertex $t$ and arcs $x \to t$ for all $x \in X$.

**Theorem.** Let $N$ be a rooted phylogenetic network on $X$. Then $N$ is terminal planar if and only if its completion $N^*$ is upward planar.

## Sources

- Vincent Moulton and Taoyang Wu, "Planar Rooted Phylogenetic Networks", *IEEE/ACM Transactions on Computational Biology and Bioinformatics* 20 (2023), 1289–1297, <https://doi.org/10.1109/tcbb.2022.3185670>. Preprint version: arXiv:2203.10156 (2022), Theorem 3.1, <https://doi.org/10.48550/arXiv.2203.10156>.
