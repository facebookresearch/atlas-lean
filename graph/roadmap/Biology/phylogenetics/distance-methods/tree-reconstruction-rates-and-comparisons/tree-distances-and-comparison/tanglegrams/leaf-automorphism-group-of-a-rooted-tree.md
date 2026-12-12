# Leaf automorphism group of a rooted tree

This page describes the symmetries of a rooted tree, meaning the leaf permutations its automorphisms induce. It answers how that group is built from the symmetries of the subtrees hanging from the root, which gives a recursive computation.

A **rooted tree** is a tree with a distinguished node, the root. Its **leaves** are its degree-one vertices. An automorphism of a rooted tree $T$ is a bijection of its vertices that maps edges to edges and fixes the root. Let $\mathrm{Aut}_L(T)$ denote the group of leaf permutations induced by automorphisms of $T$. The group of a single leaf is trivial. For $k \ge 1$, $\mathfrak{S}_k$ is the symmetric group on $k$ objects.

For a group $G$, the **wreath product** $G \wr \mathfrak{S}_k$ is the set $G^k \times \mathfrak{S}_k$, where $G^k$ is the $k$-fold direct product of $G$. The product on it is $(g, \sigma)(g', \sigma') = (g\,\sigma(g'), \sigma\sigma')$, where $\sigma(g)$ is the element of $G^k$ with $i$th component $g_{\sigma(i)}$.

Let the root of $T$ have daughters that are the roots of subtrees $T_1, \dots, T_r$, the **root subtrees**. Group them into $N$ classes, so that subtrees in one class are isomorphic to one another and subtrees in different classes are not. For $j = 1, \dots, N$, let class $j$ consist of $k_j$ subtrees and let $R_j$ be one of them.

**Theorem** (Jordan). $\mathrm{Aut}_L$ of a rooted tree is a direct product of wreath products of the automorphism groups of its root subtrees with symmetric groups permuting isomorphic subtrees: $\mathrm{Aut}_L(T) = \prod_{j=1}^{N} \mathrm{Aut}_L(R_j) \wr \mathfrak{S}_{k_j}$.

## Sources

- Frederick A. Matsen, Sara C. Billey, Arnold Kas, Matjaž Konvalinka, Tanglegrams: a reduction tool for mathematical phylogenetics, arXiv:1507.04784 (2015). <https://doi.org/10.48550/arXiv.1507.04784>. Published version: IEEE/ACM Transactions on Computational Biology and Bioinformatics 15(1) (2018), 343–349, <https://doi.org/10.1109/tcbb.2016.2613040>; Theorem 5 of the arXiv version.
