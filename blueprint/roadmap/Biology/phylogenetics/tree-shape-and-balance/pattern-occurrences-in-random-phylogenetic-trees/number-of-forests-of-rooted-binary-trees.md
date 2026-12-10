# Number of forests of rooted binary trees

This page counts forests of rooted binary phylogenetic trees on a fixed leaf set. It asks in how many ways a set of $n$ labelled leaves can be split among $k$ rooted binary phylogenetic trees.

A rooted binary phylogenetic tree is a rooted tree with labelled leaves and unlabelled interior vertices of out-degree $2$ (when directed away from the root). A forest of $k$ rooted binary phylogenetic trees on a set of size $n$ is a collection of $k$ such trees whose leaf sets are disjoint and together partition that set. Here $m!$ is the factorial of $m$.

**Lemma (Carter et al.).** For $n\ge k\ge 1$, the number of forests of $k$ rooted binary phylogenetic trees whose leaf sets partition a set of size $n$ is

$$N(n,k)=\frac{(2n-k-1)!}{(n-k)!\,(k-1)!\,2^{n-k}}.$$

## Depends on

None.

## Proof depends on

None.

## Sources

- F. Bienvenu and M. Steel, "0–1 laws for pattern occurrences in phylogenetic trees and networks", Bulletin of Mathematical Biology 86(8) (2024) 94, <https://doi.org/10.1007/s11538-024-01316-x>, PMCID PMC11561131. Lemma 1 (Section 2).
