# Hierarchy-preserving maps induce a partial order

This page concerns the relation on rooted phylogenetic trees given by the existence of a hierarchy-preserving map from one tree's hierarchy to another's. It asks what kind of order relation this is on the set of all trees with a given leaf set.

**Setting.** Let $RP(X)$ be the set of rooted phylogenetic trees on a finite leaf set $X$, $|X|=n$. These are rooted trees with no vertices of degree 2 other than the root, whose leaves are bijectively labelled by $X$. The cluster of a vertex $v$ is the set of leaves descending from $v$. Let $H(T)$ be the hierarchy (set of clusters) of $T$: it contains $X$ and all singletons, and any two clusters are disjoint or nested. A map $\delta:H(T)\to H(T')$ is *hierarchy-preserving* if it is the identity on singletons and, for all clusters $A,B$ of $T$,

1. (enveloping) $A\subseteq\delta(A)$, and
2. (subset-preserving) $A\subsetneq B$ implies $\delta(A)\subsetneq\delta(B)$.

Write $T\le_{\rm HP}T'$ if such a map exists.

**Theorem.** $\le_{\rm HP}$ is a partial order on $RP(X)$.

## Expansion

A hierarchy-preserving map witnesses that $T'$ resolves the nesting pattern of $T$: each cluster of $T$ sits inside a cluster of $T'$, and strict nestings are kept strict. Antisymmetry follows because enveloping maps in both directions force equal cluster sizes level by level.

## Sources

- Michael Hendriksen and Andrew Francis, "A partial order and cluster-similarity metric on rooted phylogenetic trees", arXiv:1906.02411 (2019), Section 2, Theorem 2.7, <https://doi.org/10.48550/arXiv.1906.02411>.
