# Embedded trees determine tree-child networks

This page asks whether the set of embedded spanning trees of a tree-child phylogenetic network determines the network up to isomorphism.

**Setting.** Let $N$ be a rooted binary phylogenetic network on a finite set $X$. It is a directed acyclic graph with one root of in-degree zero and leaves (out-degree zero, in-degree one) labelled by $X$. Every other vertex is either a tree vertex (in-degree one, out-degree two) or a reticulation (in-degree two, out-degree one). Deleting one of the two incoming arcs at every reticulation gives a rooted tree $T_R$, one for each choice $R$. Forgetting directions, the **embedded spanning trees** $S(N)$ are these trees up to isomorphisms fixing $X$. $N$ is **tree-child** if every non-leaf vertex has a child that is a tree vertex or a leaf. Two networks $N$ and $N'$ on $X$ are **isomorphic** if there is a directed graph isomorphism between them that is the identity on $X$.

**Theorem.** For tree-child networks $N, N'$ on $X$, $S(N) = S(N')$ if and only if $N$ and $N'$ are isomorphic.

## Expansion

Tree-child networks have a cherry or a reticulated cherry, and reducing one keeps the network tree-child. Induction on this reduction shows that the set of spanning trees determines the network.

## Sources

- Andrew Francis and Vincent Moulton, "Identifiability of tree-child phylogenetic networks under a probabilistic recombination-mutation model of evolution", arXiv:1712.04223 (2017), Theorem 3.5, <https://doi.org/10.48550/arXiv.1712.04223>. Published version: Journal of Theoretical Biology, Volume 446, 7 June 2018, Pages 160-167, <https://doi.org/10.1016/j.jtbi.2018.03.011>.
