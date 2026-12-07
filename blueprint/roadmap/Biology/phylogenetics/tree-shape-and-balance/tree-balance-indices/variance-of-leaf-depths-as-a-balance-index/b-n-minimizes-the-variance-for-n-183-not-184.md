# B_n minimizes the variance for n ≤ 183, not 184

This page asks for which numbers of leaves the maximally balanced tree $B_n$ has the smallest variance of the leaves' depths among bifurcating trees. Most other balance indices rank $B_n$ as the most balanced tree.

**Definitions.** Rooted trees here have no out-degree-1 nodes. A tree is **bifurcating** when every internal node has exactly two children. For a rooted tree $T$ with leaf set $L(T)$, $|L(T)| = n$, let $\delta_T(x)$ be the depth of leaf $x$ (number of edges from the root), $S(T) = \sum_x\delta_T(x)$ the Sackin index and $S^{(2)}(T) = \sum_x\delta_T(x)^2$. The **variance of the leaves' depths** is

$$V(T) = \frac1n S^{(2)}(T) - \frac{1}{n^2}S(T)^2.$$

A bifurcating tree is **maximally balanced** ($B_n$) if at every internal node the descendant leaves split into two sets whose sizes differ by at most $1$. For each $n$ there is exactly one such tree with $n$ leaves.

**Theorem.** Among bifurcating trees, $B_n$ minimizes $V$ for every $n \le 183$, but not for $n = 184$: a tree with $174$ leaves of depth $8$, $9$ of depth $7$ and $1$ of depth $2$ has $V \approx 0.2379 < V(B_{184}) \approx 0.2382$.

## Expansion

The intuition is that $V$ depends only on the multiset of depths. The trees depth-equivalent to $B_n$ (trees with the same multiset of leaf depths) have leaves on at most two consecutive levels and minimize the Sackin index, but they minimize the spread only while $n$ is close to a power of $2$. Far from powers of $2$, putting almost all leaves on one level and paying for a single very shallow leaf reduces the variance below that of the two-level configuration. So $V$ agrees with Sackin, Colless and cophenetic indices on the most imbalanced tree but not on the most balanced one.

## Sources

- T. M. Coronado, A. Mir, F. Rosselló, L. Rotger, "On Sackin's original proposal: the variance of the leaves' depths as a phylogenetic balance index", BMC Bioinformatics 21 (2020) 154, Results, paragraph before Theorem 2, and Fig. 2, <https://doi.org/10.1186/s12859-020-3405-1>, PMCID PMC7181513.
