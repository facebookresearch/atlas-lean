# Centroid rooting preserves tree automorphisms

This page relates the symmetries of an unrooted tree to those of a rooted tree, using a canonical way to choose a root: at the centroid. It answers how the automorphism group of an unrooted tree can be computed from the rooted case.

An automorphism of an unrooted tree is a bijection of its vertices that maps edges to edges. An automorphism of a rooted tree must also fix the root. For a node $x$ of a tree $T$, removing $x$ and its edges leaves disjoint subtrees $X_1, \dots, X_k$. The **weight** $w(x)$ is the largest number of nodes among $X_1, \dots, X_k$. A **centroid** of $T$ is a node whose weight is minimal over all nodes of $T$. Every tree has either a unique centroid or two adjacent centroids (Jordan). Let $T_r$ be the rooted tree obtained from an unrooted tree $T$ by rooting it at its unique centroid, or at a new node on the edge joining its two centroids.

**Theorem.** An unrooted tree has the same automorphism group as the rooted tree obtained by rooting it at its unique centroid, or at a new node on the edge joining its two centroids. That is, the automorphism group of $T$ is that of $T_r$.

## Sources

- Frederick A. Matsen, Sara C. Billey, Arnold Kas, Matjaž Konvalinka, Tanglegrams: a reduction tool for mathematical phylogenetics, arXiv:1507.04784 (2015). <https://doi.org/10.48550/arXiv.1507.04784>. Published version: IEEE/ACM Transactions on Computational Biology and Bioinformatics 15(1) (2018), 343–349, <https://doi.org/10.1109/tcbb.2016.2613040>; Theorem 10 and Corollary 11 of the arXiv version.
