# Unique maximal hierarchy-preserving map

This page concerns hierarchy-preserving maps between the hierarchies of two rooted phylogenetic trees on the same leaf set. It asks whether, among all such maps from one tree to another, there is a single largest one.

**Setting.** Let $RP(X)$ be the set of rooted phylogenetic trees on a finite leaf set $X$, $|X|=n$. These are rooted trees with no vertices of degree 2 other than the root, whose leaves are bijectively labelled by $X$. The cluster of a vertex $v$ is the set of leaves descending from $v$. Let $H(T)$ be the hierarchy (set of clusters) of $T$: it contains $X$ and all singletons, and any two clusters are disjoint or nested. A map $\delta:H(T)\to H(T')$ is *hierarchy-preserving* if it is the identity on singletons and, for all clusters $A,B$ of $T$,

1. (enveloping) $A\subseteq\delta(A)$, and
2. (subset-preserving) $A\subsetneq B$ implies $\delta(A)\subsetneq\delta(B)$.

A map $T\to T'$ here means a map $H(T)\to H(T')$. A hierarchy-preserving map $\delta:H(T)\to H(T')$ is *maximal* if there is no hierarchy-preserving map $\varphi:H(T)\to H(T')$ with $\varphi\ne\delta$ and $\delta(A)\subseteq\varphi(A)$ for all $A\in H(T)$.

**Theorem.** Let $T,T'\in RP(X)$. If a hierarchy-preserving map $T\to T'$ exists, there is a unique maximal one (pointwise largest images).

## Sources

- Michael Hendriksen and Andrew Francis, "A partial order and cluster-similarity metric on rooted phylogenetic trees", arXiv:1906.02411 (2019), Section 2, Theorem 2.5, <https://doi.org/10.48550/arXiv.1906.02411>.
