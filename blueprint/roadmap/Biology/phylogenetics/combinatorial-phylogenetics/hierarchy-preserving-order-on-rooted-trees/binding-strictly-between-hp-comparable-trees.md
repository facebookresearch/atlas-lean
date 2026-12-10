# Binding strictly between HP-comparable trees

This page concerns two rooted phylogenetic trees related by a hierarchy-preserving map, and the operation of binding, which merges sibling clusters of a tree into one new cluster. It asks when binding two clusters of the smaller tree gives a tree that lies strictly between the two.

**Setting.** Let $RP(X)$ be the set of rooted phylogenetic trees on a finite leaf set $X$, $|X|=n$. These are rooted trees with no vertices of degree 2 other than the root, whose leaves are bijectively labelled by $X$. The cluster of a vertex $v$ is the set of leaves descending from $v$. Let $H(T)$ be the hierarchy (set of clusters) of $T$: it contains $X$ and all singletons, and any two clusters are disjoint or nested. A map $\delta:H(T)\to H(T')$ is *hierarchy-preserving* if it is the identity on singletons and, for all clusters $A,B$ of $T$,

1. (enveloping) $A\subseteq\delta(A)$, and
2. (subset-preserving) $A\subsetneq B$ implies $\delta(A)\subsetneq\delta(B)$.

Write $T\le_{\rm HP}T'$ if such a map exists, and $T<_{\rm HP}T'$ if moreover $T\ne T'$. A hierarchy-preserving map $\delta:H(T)\to H(T')$ is *maximal* if there is no hierarchy-preserving map $\varphi:H(T)\to H(T')$ with $\varphi\ne\delta$ and $\delta(A)\subseteq\varphi(A)$ for all $A\in H(T)$. A cluster $A$ of $T$ is an *inclusion-maximal subcluster* of a cluster $D$ if $A\subsetneq D$ and no cluster $M$ of $T$ satisfies $A\subsetneq M\subsetneq D$. For a cluster $D$ of $T$ and inclusion-maximal subclusters $A_1,\dots,A_m$ of $D$ ($m\ge2$) whose union is not $D$, $T^D_{A_1\cup\dots\cup A_m}$ is the tree obtained by deleting the non-singleton $A_i$ and adding the cluster $A_1\cup\dots\cup A_m$.

**Theorem.** If $T\le_{\rm HP}T'$ with maximal map $\delta$, and $A,B,C$ are inclusion-maximal subclusters of some cluster $D$ with $\delta(A)=\delta(B)\supseteq A\cup B\cup C$, then $T<_{\rm HP}T^D_{A\cup B}<_{\rm HP}T'$.

## Sources

- Michael Hendriksen and Andrew Francis, "A partial order and cluster-similarity metric on rooted phylogenetic trees", arXiv:1906.02411 (2019), Section 2, Theorem 2.11, <https://doi.org/10.48550/arXiv.1906.02411>.
