# Star tree is the minimum of the HP order

This page concerns the bottom of the hierarchy-preserving order on rooted phylogenetic trees with a fixed leaf set. It asks which tree, if any, lies below every other tree in that order.

**Setting.** Let $RP(X)$ be the set of rooted phylogenetic trees on a finite leaf set $X$, $|X|=n$. These are rooted trees with no vertices of degree 2 other than the root, whose leaves are bijectively labelled by $X$. The cluster of a vertex $v$ is the set of leaves descending from $v$. Let $H(T)$ be the hierarchy (set of clusters) of $T$: it contains $X$ and all singletons, and any two clusters are disjoint or nested. The *star tree* $S$ is the tree in $RP(X)$ whose only clusters are $X$ and the singletons, so all leaves hang directly from the root. A map $\delta:H(T)\to H(T')$ is *hierarchy-preserving* if it is the identity on singletons and, for all clusters $A,B$ of $T$,

1. (enveloping) $A\subseteq\delta(A)$, and
2. (subset-preserving) $A\subsetneq B$ implies $\delta(A)\subsetneq\delta(B)$.

Write $T\le_{\rm HP}T'$ if such a map exists. A *minimum* of $\le_{\rm HP}$ is a tree lying $\le_{\rm HP}$ every tree in $RP(X)$.

**Proposition.** In $(RP(X),\le_{\rm HP})$ the star tree is the minimum: $S\le_{\rm HP}T$ for every $T\in RP(X)$.

## Expansion

Any two trees, binary ones included, are joined by a path in the **undirected** Hasse diagram, for example down to the star tree (the minimum) and back up. This is why the induced Hasse diagram gives a connected and local tree space.

## Sources

- Michael Hendriksen and Andrew Francis, "A partial order and cluster-similarity metric on rooted phylogenetic trees", arXiv:1906.02411 (2019), Section 2, remark preceding Proposition 2.12 (and the observation following Definition 2.13), <https://doi.org/10.48550/arXiv.1906.02411>.
