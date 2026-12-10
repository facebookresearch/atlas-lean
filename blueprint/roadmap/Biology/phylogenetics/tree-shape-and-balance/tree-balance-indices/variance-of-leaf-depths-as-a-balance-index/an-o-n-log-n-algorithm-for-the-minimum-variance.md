# An O(n log n) algorithm for the minimum variance

This page asks how fast one can compute the smallest variance of the leaves' depths over all bifurcating trees with $n$ leaves, together with the type of trees that reach it.

**Definitions.** Rooted trees here have no out-degree-1 nodes. A tree is **bifurcating** when every internal node has exactly two children. For a rooted tree $T$ with leaf set $L(T)$, $|L(T)| = n$, let $\delta_T(x)$ be the depth of leaf $x$ (number of edges from the root), and let $\delta(T)$ be the depth of $T$, the largest depth of a leaf. Let $S(T) = \sum_x\delta_T(x)$ be the Sackin index and $S^{(2)}(T) = \sum_x\delta_T(x)^2$. The **variance of the leaves' depths** is

$$V(T) = \frac1n S^{(2)}(T) - \frac{1}{n^2}S(T)^2.$$

Take an integer $j \ge 0$ and positive integers $l_1 < \dots < l_j$. A bifurcating tree $T$ with $n$ leaves and depth $\delta = \delta(T)$ is **of type $T_{n;l_1,\dots,l_j}$** when its leaves have only the depths $\delta$ and $\delta - 1$, plus a single leaf of each depth $\delta - l_i$, for $i = 1,\dots,j$. Let $m = \lfloor\log_2 n\rfloor$.

**Proposition.** Minimizers belong to explicit families of trees, which yields an $O(n\log n)$ algorithm for the minimum: because every minimizer of $V$ among bifurcating trees with $n \ge 5$ leaves is of some type $T_{n;l_1,\dots,l_j}$ (see [Types of the bifurcating variance minimizers](types-of-the-bifurcating-variance-minimizers.md)), Algorithm 1, which searches the candidate types $T_{n;l_1,\dots,l_j}$ with $j \ge 0$ and $5 \le l_1 < \dots < l_j \le m$, computes the minimum value of $V$ over bifurcating trees with $n$ leaves and the type of trees that achieve it, in time $O(n\log n)$.

## Expansion

For each $j \ge 1$ there are $\binom{m-4}{j}$ sequences $5 \le l_1 < \dots < l_j \le m$, and the algorithm does $O(j)$ operations for each one. So the total work is $O\left(\sum_{j=1}^{m-4}\binom{m-4}{j}j\right) = O(2^{m-5}m) = O(n\log n)$.

## Sources

- T. M. Coronado, A. Mir, F. Rosselló, L. Rotger, "On Sackin's original proposal: the variance of the leaves' depths as a phylogenetic balance index", BMC Bioinformatics 21 (2020) 154, Algorithm 1 and its running-time analysis (Results), <https://doi.org/10.1186/s12859-020-3405-1>, PMCID PMC7181513.
