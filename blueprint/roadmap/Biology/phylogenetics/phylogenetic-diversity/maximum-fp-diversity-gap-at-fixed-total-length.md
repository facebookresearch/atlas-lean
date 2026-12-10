# Maximum FP diversity gap at fixed total length

This page asks how large the gap between the phylogenetic diversity of a set of $k$ leaves and the sum of their Fair Proportion indices can be. It considers all rooted binary trees on a fixed leaf set whose edge lengths sum to a fixed total $m$, and it asks which trees and sets reach the largest gap.

**Setting.** Let $(\mathcal T, \ell)$ be a rooted binary phylogenetic $X$-tree with root $\rho$ and nonnegative edge lengths, $n = |X|$, and total length $L(\mathcal T, \ell) = \sum_e \ell(e)$. For $Y \subseteq X$, $PD(Y)$ is the total length of the edges on paths from the root to $Y$. For an edge $e = (u, v)$, the leaves *below* $v$ are the leaves that a directed path from $v$ reaches. The Fair Proportion index of a leaf $x$ is

$$FP(x) = \sum_{e \in P(\rho, x)} \frac{\ell(e)}{n(e)},$$

where $P(\rho, x)$ is the path from the root $\rho$ to $x$ and $n(e)$ is the number of leaves below $e$. The index sums to $PD(X)$ over all leaves, but for a proper subset the *diversity difference*

$$\Delta_{FP}(Y) = PD(Y) - \sum_{x \in Y} FP(x)$$

is generally positive.

**Theorem.** Let $2 \le k \le n - 1$ and $m > 0$. Over all trees with $L(\mathcal T, \ell) = m$ and all $Y$ with $|Y| = k$, $\max \Delta_{FP}(Y) = m\left(1 - \dfrac{1}{n - k + 1}\right)$, attained exactly when some edge $e = (u, v)$ carries all the length $m$, $X \setminus Y$ lies below $v$, and exactly one leaf of $Y$ lies below $v$.

*Remark (range of $k$).* Theorem 4.1 of the source prints $1 \le k \le n - 1$. At $k = 1$ the characterization needs an edge $(u, v)$ with all of $X$ below $v$. A tree whose root has out-degree two (no root edge) does not have such an edge, so the maximum is not attained. For example, for $n = 2$ and $k = 1$, $\Delta_{FP} = 0$ for every tree.

## Expansion

Only edges with descendants both in $Y$ and outside $Y$ contribute to $\Delta_{FP}$. Such an edge is fully counted in $PD(Y)$, but the index shares its length with leaves outside $Y$. Concentrating all length on one edge and placing a single $Y$-leaf below it beside the $n - k$ leaves outside $Y$ leaves that leaf with share $1/(n - k + 1)$ under FP.

## Sources

- Magnus Bordewich and Charles Semple, "Quantifying the difference between phylogenetic diversity and diversity indices", Journal of Mathematical Biology 88 (2024), 40, <https://doi.org/10.1007/s00285-024-02059-y>; numbering as in arXiv:2304.10725: Theorem 4.1.
