# Large Yule–Harding trees contain a snowflake

This page asks whether a snowflake is likely to appear in a large random binary tree from the Yule–Harding model once its root is suppressed. The Yule–Harding model is the tree-shape distribution that many birth–death models give.

An unrooted binary phylogenetic tree is an unrooted tree with labelled leaves and unlabelled interior vertices of degree $3$. A **snowflake** in such a tree $T$ is a subtree consisting of a distinguished interior vertex $v$ (its centre) together with six interior vertices at distance $2$ from $v$. Equivalently, $v$ is the centre of a snowflake if and only if every leaf of $T$ is at distance at least $3$ from $v$.

A Yule–Harding tree on $n$ leaves is a random rooted binary phylogenetic tree on $n$ leaves whose shape has the Yule–Harding distribution. Birth–death processes give this distribution on tree shapes under a fairly wide range of conditions.

Suppressing the root means deleting the root vertex, which has degree $2$, and joining its two neighbours by one edge. The result $\widetilde T_n$ is an unrooted binary phylogenetic tree. Equivalently, $\widetilde T_n$ is built as follows. Start with the tree on two leaves. For each next leaf, choose a pendant edge (an edge incident with a leaf) uniformly at random, and attach the new leaf to a vertex that subdivides this edge.

**Proposition.** Let $\widetilde T_n$ be the unrooted tree obtained by suppressing the root of a Yule–Harding tree on $n$ leaves. Then the probability that $\widetilde T_n$ contains a snowflake tends to $1$ as $n\to\infty$.

## Depends on

None.

## Proof depends on

None.

## Expansion

For Yule–Harding trees, the root split is uniform on $\{1,\dots,n-1\}$. This split is the number of leaves of one of the two subtrees at the root. So with high probability the root sits atop a complete balanced binary tree of depth $4$, which contains a snowflake once the root is suppressed.

## Sources

- F. Bienvenu and M. Steel, "0–1 laws for pattern occurrences in phylogenetic trees and networks", Bulletin of Mathematical Biology 86(8) (2024) 94, <https://doi.org/10.1007/s11538-024-01316-x>, PMCID PMC11561131. Proposition 5 (Section 2).
