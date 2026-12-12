# Tanglegram classes as double cosets

This page describes the isomorphism classes of tanglegrams on a fixed pair of trees with the same number of leaves, both ordered and unordered. Once both leaf sets are labelled by $[n]$, it answers which subsets of the symmetric group these classes are.

Let $T$ and $S$ be (rooted or unrooted) trees with $n$ leaves each, with leaf sets $L(T)$ and $L(S)$. An **ordered tanglegram** on $(T,S)$ is a triple $(T,\phi,S)$ with $\phi: L(T) \to L(S)$ a bijection; an **unordered tanglegram** is a pair $(\{T,S\},\phi)$ in which the two trees are not ordered. A tree automorphism is determined by the permutation it induces on the leaves; let $\mathrm{Aut}_L(T)$ denote the group of leaf permutations induced by automorphisms of $T$. Two tanglegrams $(T,\phi,S)$ and $(T,\phi',S)$ are **isomorphic** if there are $g \in \mathrm{Aut}_L(T)$ and $h \in \mathrm{Aut}_L(S)$ with $h \circ \phi = \phi' \circ g$.

Identify $L(T)$ and $L(S)$ with $[n] = \{1,\dots,n\}$. Then $\phi$ becomes a permutation $w$ in the symmetric group $\mathfrak{S}_n$ of $[n]$, and $\mathrm{Aut}_L(T), \mathrm{Aut}_L(S)$ become subgroups of $\mathfrak{S}_n$. For subgroups $H, K$ of $\mathfrak{S}_n$ and $w \in \mathfrak{S}_n$, the **double coset** $HwK$ is the set $\{hwk : h \in H,\ k \in K\}$, and $H\backslash \mathfrak{S}_n / K$ denotes the set of these double cosets.

**Proposition.** Let $H = \mathrm{Aut}_L(S)$ and $K = \mathrm{Aut}_L(T)$. The tanglegrams isomorphic to $(T,w,S)$ correspond bijectively to the elements of the double coset $\mathrm{Aut}_L(S)\, w\, \mathrm{Aut}_L(T)$, so isomorphism classes of ordered tanglegrams on $(T,S)$ are the double cosets $\mathrm{Aut}_L(S)\backslash \mathfrak{S}_n / \mathrm{Aut}_L(T)$. Isomorphism classes of unordered tanglegrams correspond to these double cosets with $H w K$ and $K w^{-1} H$ identified.

## Expansion

An isomorphism replaces $w$ by $h w g^{-1}$ with $h \in \mathrm{Aut}_L(S)$ and $g \in \mathrm{Aut}_L(T)$, so isomorphism classes are exactly orbits of the two-sided action, that is, double cosets. Swapping the two trees inverts the bijection, which gives the identification for unordered tanglegrams. The point of the reduction is that any question about pairs of leaf-labelled trees that is invariant under relabelling (a tree distance, a rearrangement count, a cophylogenetic score) is a function on tanglegrams. Distinct problems are therefore indexed by double cosets rather than by all $n!$ labellings.

## Sources

- Frederick A. Matsen, Sara C. Billey, Arnold Kas, Matjaž Konvalinka, Tanglegrams: a reduction tool for mathematical phylogenetics, arXiv:1507.04784 (2015). <https://doi.org/10.48550/arXiv.1507.04784>. Published version: IEEE/ACM Transactions on Computational Biology and Bioinformatics 15(1) (2018), 343–349, <https://doi.org/10.1109/tcbb.2016.2613040>; Proposition 14 of the arXiv version.
