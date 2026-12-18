# Proper paths in BHV tree space

Let $T,T'$ be trees in BHV tree space $\mathcal T_n$ on the leaf set $X=\{0,\ldots,n\}$, with disjoint, nonempty sets $E,E'$ of positive-length interior edges. Identify each edge with the unordered bipartition of $X$ obtained by deleting it. Two splits are compatible if at least one intersection of a side of the first split with a side of the second is empty. Two sets of splits are compatible if every split in the first is compatible with every split in the second. Assume that no split in $E$ is compatible with all of $E'$ and that no split in $E'$ is compatible with all of $E$. Two arbitrary trees are reduced to this case by first separating off every split of either tree that is compatible with all splits of the other tree: its length, taken to be zero in a tree that lacks the split, is a separate coordinate that changes linearly along the geodesic. The splits that remain satisfy the assumption, or none remain in either tree and only the linear coordinates are left. For $S\subseteq E\cup E'$, write $\lVert S\rVert=(\sum_{e\in S}\ell(e)^2)^{1/2}$, where $\ell(e)$ is the length in the endpoint tree containing $e$.

Take ordered partitions $(A_1,\ldots,A_k)$ of $E$ and $(B_1,\ldots,B_k)$ of $E'$ into nonempty blocks, with $k\ge 1$. Require (P1): $A_i$ is compatible with $B_j$ whenever $1\le j<i\le k$; and (P2): $\lVert A_i\rVert/\lVert B_i\rVert\le \lVert A_{i+1}\rVert/\lVert B_{i+1}\rVert$ for $1\le i<k$. For $0\le i\le k$, let $S_i=B_1\cup\cdots\cup B_i\cup A_{i+1}\cup\cdots\cup A_k$, taking a union over no blocks to be empty. Let $\mathcal O(S_i)$ be the closed orthant with nonnegative length coordinates indexed by $S_i$ and all other interior-edge lengths zero. A proper path with this support is a path from $T$ to $T'$ of least BHV length among paths contained in $\bigcup_{i=0}^k\mathcal O(S_i)$.

## Depends on

- [Tree Space](../../splits-and-quartets/tree-spaces-and-split-systems/phylogenetic-tree-space/tree-space.md)
- [Bhv Dist](../../splits-and-quartets/tree-spaces-and-split-systems/phylogenetic-tree-space/bhv-dist.md)

## Proof depends on

None.

## Sources

- M. Owen and J. S. Provan, A Fast Algorithm for Computing Geodesic Distances in Tree Space, IEEE/ACM Transactions on Computational Biology and Bioinformatics 8 (2011), 2–13, arXiv:0907.3942v2, Section 2.3, the definition following Theorem 2.3 and the endpoint indexing in Theorem 2.4.
