# Recurrence for optimal binary coding trees

This page concerns binary coding trees of a Hi-C matrix with a fixed number of leaves. It asks how the minimum structural entropy over such trees on all bins relates to the minima over such trees on shorter intervals of bins.

**Definitions.** Let $X = (x_{ij})_{1\le i,j\le n}$ be a symmetric nonnegative Hi-C matrix on bins $b_1,\dots,b_n$ with zero diagonal, and $2m = \sum_{i,j} x_{ij}$. A coding tree $T$ is a rooted tree whose root $\lambda_T$ codes all bins, each node $u$ codes a set $b_T(u)$ of consecutive bins, and the children of a node partition its bins. The leaves of $T$ are its nodes without children. A coding tree is binary when each non-leaf node has exactly two children. For a set $U$ of bins let $V(U) = \sum_{i\in U}\sum_{j} x_{ij}$ (volume) and $g(U) = \sum_{i\in U}\sum_{j\notin U} x_{ij}$ (cut), and write $V(u)$, $g(u)$ for $U = b_T(u)$. The structural entropy of a non-root node $u$ with parent $p(u)$, and of a bin $b_i$ lying in leaf $e(i)$, are

$$S_T(X;u) = -\frac{g(u)}{2m}\log_2\frac{V(u)}{V(p(u))},\qquad S_T(X;b_i) = -\frac{g(b_i)}{2m}\log_2\frac{V(b_i)}{V(e(i))},$$

and the entropy of the tree is $S_T(X) = \sum_{u\in T} S_T(X;u) + \sum_{i=1}^n S_T(X;b_i)$ (the root contributes $0$).

For $1\le i\le j\le n$ write $b_{i..j}$ for the bins $b_i,\dots,b_j$. A coding tree on $b_{i..j}$ is defined in the same way, with its root coding $b_{i..j}$. Its entropy is the sum of $S_T(X;u)$ over its non-root nodes and of $S_T(X;b_s)$ over its bins $b_s$, with $V$, $g$ and $2m$ always taken in the whole matrix $X$. The number $S(i{:}j,k)$ is the minimum of this entropy over binary coding trees on $b_{i..j}$ with $k$ leaves, and it is $+\infty$ when no such tree exists (when $k > j-i+1$).

For $1\le i_l\le j<i_r\le n$, the entropies of the left child $b_{i_l..j}$ and of the right child $b_{j+1..i_r}$ of a node coding $b_{i_l..i_r}$ are

$$H_l(i_l{:}i_r,j) = -\frac{g(b_{i_l..j})}{2m}\log_2\frac{V(b_{i_l..j})}{V(b_{i_l..i_r})},\qquad H_r(i_l{:}i_r,j) = -\frac{g(b_{j+1..i_r})}{2m}\log_2\frac{V(b_{j+1..i_r})}{V(b_{i_l..i_r})}.$$

**Lemma.** Let $S(i{:}j,k)$ be the minimum entropy of a binary coding tree on bins $b_i,\dots,b_j$ with $k$ leaves, and $H_l(i_l{:}i_r,j)$, $H_r(i_l{:}i_r,j)$ the entropies of the left child $b_{i_l..j}$ and right child $b_{j+1..i_r}$ of a node coding $b_{i_l..i_r}$. Then, for every $k\ge 2$,

$$S(1{:}n,k) = \min_{1\le i<n,\ 1\le k_1<k}\Big[S(1{:}i,k_1) + S(i+1{:}n,k-k_1) + H_l(1{:}n,i) + H_r(1{:}n,i)\Big].$$

## Expansion

Because every node codes an interval of bins, the optimal subtrees on the two sides of a split are independent, which gives the recurrence. Here $k_1$ and $k-k_1$ are the numbers of leaves in the left and right subtrees of the root.

## Sources

- Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical topologically associated domains with optimized structural information", Genome Biology 22:45 (2021), Methods, Eq (5), <https://doi.org/10.1186/s13059-020-02234-6>, PMCID PMC7831269.
