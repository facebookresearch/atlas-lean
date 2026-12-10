# Hierarchy-preserving order refines refinement

This page compares two orders on rooted phylogenetic trees with a common leaf set. The first is the order given by hierarchy-preserving maps, and the second is the classical refinement order, in which one tree's clusters all appear in another. It asks how the two orders are related.

**Setting.** Let $RP(X)$ be the set of rooted phylogenetic trees on a finite leaf set $X$, $|X|=n$. These are rooted trees with no vertices of degree 2 other than the root, whose leaves are bijectively labelled by $X$. The cluster of a vertex $v$ is the set of leaves descending from $v$. Let $H(T)$ be the hierarchy (set of clusters) of $T$: it contains $X$ and all singletons, and any two clusters are disjoint or nested. A map $\delta:H(T)\to H(T')$ is *hierarchy-preserving* if it is the identity on singletons and, for all clusters $A,B$ of $T$,

1. (enveloping) $A\subseteq\delta(A)$, and
2. (subset-preserving) $A\subsetneq B$ implies $\delta(A)\subsetneq\delta(B)$.

Write $T\le_{\rm HP}T'$ if such a map exists. In the classical refinement order, $T'$ is a refinement of $T$ when every cluster of $T$ is a cluster of $T'$.

**Proposition.** The order $\le_{\rm HP}$ refines the classical refinement order: if every cluster of $T$ is a cluster of $T'$, then $T\le_{\rm HP}T'$.

## Sources

- Michael Hendriksen and Andrew Francis, "A partial order and cluster-similarity metric on rooted phylogenetic trees", arXiv:1906.02411 (2019), Section 2, Proposition 2.14, <https://doi.org/10.48550/arXiv.1906.02411>.
