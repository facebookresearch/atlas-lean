# Equal-depth trees have minimum variance zero

This page asks which rooted trees with a given number $n$ of leaves have the smallest variance of the leaves' depths, and what that smallest value is. Multifurcations are allowed.

**Definitions.** Rooted trees here have no out-degree-1 nodes (every internal node has at least two children). Fix $n$ and consider all such trees with $n$ leaves. For such a rooted tree $T$ with leaf set $L(T)$, $|L(T)| = n$, let $\delta_T(x)$ be the depth of leaf $x$ (number of edges from the root), $S(T) = \sum_x\delta_T(x)$ the Sackin index and $S^{(2)}(T) = \sum_x\delta_T(x)^2$. The **variance of the leaves' depths** is

$$V(T) = \frac1n S^{(2)}(T) - \frac{1}{n^2}S(T)^2.$$

The **rooted star** with $n$ leaves is the tree of depth $1$. All its $n$ leaves are children of the root, so all have depth $1$.

**Theorem.** The minimum over all rooted trees is $0$, attained exactly by trees whose leaves all have the same depth (e.g. the rooted star).

## Sources

- T. M. Coronado, A. Mir, F. Rosselló, L. Rotger, "On Sackin's original proposal: the variance of the leaves' depths as a phylogenetic balance index", BMC Bioinformatics 21 (2020) 154, Results, paragraph after Theorem 1 on the minimum value of $V$ on multifurcating trees, <https://doi.org/10.1186/s12859-020-3405-1>, PMCID PMC7181513.
