# Binary trees are exactly the HP-maximal trees

This page concerns the top of the hierarchy-preserving order on rooted phylogenetic trees with a fixed leaf set. It asks which trees admit no strictly larger tree in that order, and whether two such trees can be compared.

**Setting.** Let $RP(X)$ be the set of rooted phylogenetic trees on a finite leaf set $X$, $|X|=n$. These are rooted trees with no vertices of degree 2 other than the root, whose leaves are bijectively labelled by $X$. A tree is *binary* if all of its vertices other than the leaves and the root have degree 3. The cluster of a vertex $v$ is the set of leaves descending from $v$. Let $H(T)$ be the hierarchy (set of clusters) of $T$: it contains $X$ and all singletons, and any two clusters are disjoint or nested. A map $\delta:H(T)\to H(T')$ is *hierarchy-preserving* if it is the identity on singletons and, for all clusters $A,B$ of $T$,

1. (enveloping) $A\subseteq\delta(A)$, and
2. (subset-preserving) $A\subsetneq B$ implies $\delta(A)\subsetneq\delta(B)$.

Write $T\le_{\rm HP}T'$ if such a map exists. A tree $T$ is *$\le_{\rm HP}$-maximal* if there is no $T'\ne T$ with $T\le_{\rm HP}T'$. Two trees are *comparable* if $T\le_{\rm HP}T'$ or $T'\le_{\rm HP}T$.

**Proposition.** The $\le_{\rm HP}$-maximal elements are exactly the binary trees. In particular two distinct binary trees are never comparable: a hierarchy-preserving map between binary trees forces them to be equal.

## Expansion

Distinct binary trees are maximal, hence incomparable.

## Sources

- Michael Hendriksen and Andrew Francis, "A partial order and cluster-similarity metric on rooted phylogenetic trees", arXiv:1906.02411 (2019), Section 2, Proposition 2.12, <https://doi.org/10.48550/arXiv.1906.02411>.
