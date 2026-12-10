# The maximum parsimony distance is a metric

This page concerns the maximum parsimony distance, which compares two unrooted phylogenetic trees on the same taxa by the largest difference between the parsimony scores of one character on the two trees. It asks whether this distance has the properties of a metric on such trees.

Let $T_1, T_2$ be unrooted phylogenetic trees on a taxon set $X$ with $|X| = n$. That is, each is a tree whose leaf set is $X$ and which has no vertex of degree 2. On this page, phylogenetic $X$-trees are these unrooted trees, and $T_1 = T_2$ means that there is an isomorphism from $T_1$ to $T_2$ that fixes every leaf. The parsimony score does not depend on the position of a root, so this page compares unrooted trees. A character is a map $f : X \to \{1,\dots,r\}$ and $l_f(T)$ its parsimony score on $T$ (the minimum number of edges whose endpoints receive different states, over extensions of $f$ to all vertices). An extension of $f$ is a map from all vertices of $T$ to the states that agrees with $f$ on the leaves. The **maximum parsimony distance** is

$$
d_{MP}(T_1,T_2) = \max_f\,\big|l_f(T_1) - l_f(T_2)\big|,
$$

the maximum over all characters on $X$ with any number of states.

**Theorem.** $d_{MP}$ is a metric on phylogenetic $X$-trees: it is nonnegative, zero exactly when $T_1 = T_2$, symmetric, and satisfies the triangle inequality.

## Expansion

The triangle inequality follows from $|l_f(T_1) - l_f(T_3)| \le |l_f(T_1) - l_f(T_2)| + |l_f(T_2) - l_f(T_3)|$ for each fixed $f$, where $T_3$ is a third unrooted phylogenetic $X$-tree. A split of a tree is the bipartition of $X$ into the leaves on the two sides of one of its edges. $d_{MP} > 0$ for distinct trees because a two-state character given by a split of one tree that is absent from the other scores $1$ on the first and at least $2$ on the second.

## Sources

- Mareike Fischer, Steven Kelk, "On the Maximum Parsimony distance between phylogenetic trees", arXiv (2014); Annals of Combinatorics (2016). Theorem 3.2. <https://doi.org/10.48550/arXiv.1402.1553>. Published version: Annals of Combinatorics 20(1) (2016), 87–113, <https://doi.org/10.1007/s00026-015-0298-1>; the locator refers to the arXiv version.
