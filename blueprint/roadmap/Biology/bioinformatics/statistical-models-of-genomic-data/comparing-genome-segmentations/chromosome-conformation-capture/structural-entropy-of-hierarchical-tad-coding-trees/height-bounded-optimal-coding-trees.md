# Height-bounded optimal coding trees

This page asks how to find a coding tree of minimum structural entropy for a Hi-C matrix when the tree may have any number of children per node, but its height and its number of leaves are bounded. It also asks how fast such a tree can be computed exactly.

**Definitions.** Let $X = (x_{ij})_{1\le i,j\le n}$ be a symmetric nonnegative Hi-C matrix on bins $b_1,\dots,b_n$ with zero diagonal, and $2m = \sum_{i,j} x_{ij}$. A coding tree $T$ is a rooted tree whose root $\lambda_T$ codes all bins, each node $u$ codes a set $b_T(u)$ of consecutive bins, and the children of a node partition its bins. A node may have more than two children. The leaves of $T$ are its nodes without children. The height of $T$ is the largest number of edges on a path from the root to a leaf. For a set $U$ of bins let $V(U) = \sum_{i\in U}\sum_{j} x_{ij}$ (volume) and $g(U) = \sum_{i\in U}\sum_{j\notin U} x_{ij}$ (cut), and write $V(u)$, $g(u)$ for $U = b_T(u)$. The structural entropy of a non-root node $u$ with parent $p(u)$, and of a bin $b_i$ lying in leaf $e(i)$, are

$$S_T(X;u) = -\frac{g(u)}{2m}\log_2\frac{V(u)}{V(p(u))},\qquad S_T(X;b_i) = -\frac{g(b_i)}{2m}\log_2\frac{V(b_i)}{V(e(i))},$$

and the entropy of the tree is $S_T(X) = \sum_{u\in T} S_T(X;u) + \sum_{i=1}^n S_T(X;b_i)$ (the root contributes $0$). An optimal tree is one of minimum $S_T(X)$ among the trees allowed.

**Theorem.** Restricting to (not necessarily binary) coding trees of height at most $h$ with at most $k$ leaves, an optimal tree is computed exactly by an analogous interval recurrence in $O(n^4 k^2 h)$ time.

## Expansion

Entropy alone always prefers more leaves, so $k$ and $h$ must be fixed or chosen by a separate criterion. Because every node codes an interval of bins, the optimal subtrees on the two sides of a split are independent, which gives the interval recurrence.

## Sources

- Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical topologically associated domains with optimized structural information", Genome Biology 22:45 (2021), Methods, Eq (6) and Theorem 2, <https://doi.org/10.1186/s13059-020-02234-6>, PMCID PMC7831269.
