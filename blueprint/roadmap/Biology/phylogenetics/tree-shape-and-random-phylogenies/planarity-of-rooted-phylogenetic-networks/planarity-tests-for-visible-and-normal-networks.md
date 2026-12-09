# Planarity tests for visible and normal networks

This page measures the cost of testing planarity properties in terms of the number of leaves, for two common classes of rooted phylogenetic networks: binary reticulation-visible networks and normal networks.

**Definitions.** A *rooted phylogenetic network* on a finite set $X$ is an acyclic digraph with a single source $\rho$ (the root), sink set $X$, and no vertex of in-degree $1$ and out-degree $1$. It is *planar* if the digraph has a drawing in the plane in which no two arcs intersect except at common endpoints. It is *upward planar* if it has a planar drawing with every arc pointing upward. It is *outer planar* if it has a planar drawing with every vertex on the outer (unbounded) face. It is *terminal planar* if it has a planar drawing with the root and all leaves on the outer face. A *corresponding drawing* is a planar drawing that has the property being tested.

A *tree vertex* is the root or a vertex of in-degree $1$. A *reticulation vertex* is a vertex of in-degree $2$ or more. A network is *binary* if the root has out-degree $2$, the leaves have in-degree $1$, and every other vertex has either in-degree $1$ and out-degree $2$, or in-degree $2$ and out-degree $1$. A vertex $v$ is *visible* if some leaf $x \in X$ has the property that every directed path from the root to $x$ passes through $v$. A network is *reticulation-visible* if every reticulation vertex is visible. A network is *tree-child* if every non-leaf vertex has a child that is a tree vertex. A network is *normal* if it is tree-child and has no arc $(u,v)$ for which there is another directed path from $u$ to $v$.

**Theorem.** Let $N$ be a rooted phylogenetic network on $X$. Whether $N$ is planar, upward planar, outer planar or terminal planar can be decided, and a corresponding drawing produced, in $O(|X|)$ time for binary reticulation-visible networks and $O(|X|^2)$ time for normal networks.

## Sources

- Vincent Moulton and Taoyang Wu, "Planar Rooted Phylogenetic Networks", *IEEE/ACM Transactions on Computational Biology and Bioinformatics* 20 (2023), 1289–1297, <https://doi.org/10.1109/tcbb.2022.3185670>. Preprint version: arXiv:2203.10156 (2022), Corollary following Theorem 3.3, <https://doi.org/10.48550/arXiv.2203.10156>.
