# Optimal k-leaf coding trees in O(k^2 n^3) time

This page asks how fast one can compute a coding tree of minimum structural entropy among the coding trees of a Hi-C matrix that have a fixed number $k$ of leaves.

**Definitions.** Let $X = (x_{ij})_{1\le i,j\le n}$ be a symmetric nonnegative Hi-C matrix on $n$ bins $b_1,\dots,b_n$ with zero diagonal, and $2m = \sum_{i,j} x_{ij}$. A coding tree $T$ is a rooted tree whose root $\lambda_T$ codes all bins, each node $u$ codes a set $b_T(u)$ of consecutive bins, and the children of a node partition its bins. The leaves of $T$ are its nodes without children. For a set $U$ of bins let $V(U) = \sum_{i\in U}\sum_{j} x_{ij}$ (volume) and $g(U) = \sum_{i\in U}\sum_{j\notin U} x_{ij}$ (cut), and write $V(u)$, $g(u)$ for $U = b_T(u)$. The structural entropy of a non-root node $u$ with parent $p(u)$, and of a bin $b_i$ lying in leaf $e(i)$, are

$$S_T(X;u) = -\frac{g(u)}{2m}\log_2\frac{V(u)}{V(p(u))},\qquad S_T(X;b_i) = -\frac{g(b_i)}{2m}\log_2\frac{V(b_i)}{V(e(i))},$$

and the entropy of the tree is $S_T(X) = \sum_{u\in T} S_T(X;u) + \sum_{i=1}^n S_T(X;b_i)$ (the root contributes $0$). For an integer $k$ with $1\le k\le n$, an optimal coding tree with $k$ leaves is a coding tree with $k$ leaves whose entropy $S_T(X)$ is minimum among all coding trees of $X$ with $k$ leaves.

**Theorem.** For every $k$, an optimal coding tree with $k$ leaves is computed in $O(k^2 n^3)$ time.

## Expansion

Entropy alone always prefers more leaves, so $k$ must be fixed or chosen by a separate criterion. Binarization (for every matrix there is a binary coding tree of minimum structural entropy) lets the search range over binary trees, whose minimum entropies on intervals of bins satisfy an interval recurrence. The $O(n^3)$ child-entropy terms are precomputed in constant time each, and each of the $O(kn^2)$ table entries takes $O(kn)$ time.

## Sources

- Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical topologically associated domains with optimized structural information", Genome Biology 22:45 (2021), Methods, Theorem 1, <https://doi.org/10.1186/s13059-020-02234-6>, PMCID PMC7831269.
