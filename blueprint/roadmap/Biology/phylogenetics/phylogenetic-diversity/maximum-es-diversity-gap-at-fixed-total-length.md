# Maximum ES diversity gap at fixed total length

This page asks how large the gap between the phylogenetic diversity of a set of $k$ leaves and the sum of their Equal Splits indices can be. It considers all rooted binary trees on a fixed leaf set whose edge lengths sum to a fixed total $m$, and it asks which trees and sets reach the largest gap.

**Setting.** Let $(\mathcal T, \ell)$ be a rooted binary phylogenetic $X$-tree with root $\rho$ and nonnegative edge lengths, $n = |X|$, and total length $L(\mathcal T, \ell) = \sum_e \ell(e)$. For $Y \subseteq X$, $PD(Y)$ is the total length of the edges on paths from the root to $Y$. For an edge $e = (u, v)$, the leaves *below* $v$ are the leaves that a directed path from $v$ reaches. The Equal Splits index of a leaf $x$ is

$$ES(x) = \sum_{e \in P(\rho, x)} \frac{\ell(e)}{\Pi(e, x)},$$

where $P(\rho, x)$ is the path from the root $\rho$ to $x$, and $\Pi(e, x) = 2^{j}$ with $j$ the number of edges from the lower end of $e$ to $x$ ($\Pi = 1$ on the pendant edge of $x$). The index sums to $PD(X)$ over all leaves, but for a proper subset the *diversity difference*

$$\Delta_{ES}(Y) = PD(Y) - \sum_{x \in Y} ES(x)$$

is generally positive.

A set $Z \subseteq X$ of leaves is a *chain* (caterpillar spine) when its leaves can be ordered $a_1, a_2, \ldots, a_r$ so that their parents $p_r, p_{r-1}, \ldots, p_1$ form a directed path in $\mathcal T$. The vertex $p_r$ is then the *first parent* of the chain. The set is still a chain when $a_1$ and $a_2$ have the same parent, so that $p_2 = p_1$.

**Theorem.** Let $2 \le k \le n - 1$ and $m > 0$. Over all trees with $L(\mathcal T, \ell) = m$ and all $Y$ with $|Y| = k$, $\max \Delta_{ES}(Y) = m\left(1 - \dfrac{1}{2^{n-k}}\right)$, attained exactly when some edge $e = (u, v)$ carries all the length $m$, $X \setminus Y$ forms a chain (caterpillar spine) whose first parent is $v$, and $Y$ has a leaf below $v$.

*Remark (range of $k$).* Theorem 4.2 of the source prints $1 \le k \le n - 1$. At $k = 1$ the characterization needs an edge $(u, v)$ with all of $X$ below $v$. A tree whose root has out-degree two (no root edge) does not have such an edge, so the maximum is not attained. For example, for $n = 2$ and $k = 1$, $\Delta_{ES} = 0$ for every tree.

## Expansion

Only edges with descendants both in $Y$ and outside $Y$ contribute to $\Delta_{ES}$. Such an edge is fully counted in $PD(Y)$, but the index shares its length with leaves outside $Y$. Concentrate all length on one edge. Under ES the share is halved at each branching, so stacking the outside leaves along a chain below that edge drives the share of the $Y$-leaves down to $2^{-(n-k)}$.

## Sources

- Magnus Bordewich and Charles Semple, "Quantifying the difference between phylogenetic diversity and diversity indices", Journal of Mathematical Biology 88 (2024), 40, <https://doi.org/10.1007/s00285-024-02059-y>; numbering as in arXiv:2304.10725: Theorem 4.2.
