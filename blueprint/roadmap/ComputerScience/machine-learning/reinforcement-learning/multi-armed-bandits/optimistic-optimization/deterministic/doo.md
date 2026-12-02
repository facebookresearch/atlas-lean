# Deterministic optimistic optimization (DOO)

Let $(X_{h,i}, x_{h,i})$ be a [hierarchical partition](../hierarchical-partition.md) of a set $\mathcal X$ with
branching factor $K$, let $f \colon \mathcal X \to \mathbb{R}$, and let $\delta \colon \mathbb{N} \to \mathbb{R}$. A
*run* of DOO for $f$ and $\delta$ with budget $n \in \mathbb{N}$ is a sequence of
[exploration trees](../exploration-trees.md) $T_0, T_1, \dots, T_n$ and a point $x(n) \in \mathcal X$ such that

1. $T_0 = \{(0, 0)\}$;
2. for $t = 1, \dots, n$, $T_t$ is obtained from $T_{t-1}$ by expanding a leaf of $T_{t-1}$ whose
   [b-value](b-value-of-a-node-for-doo.md) for $f$ and $\delta$ is the largest among the leaves of $T_{t-1}$;
3. $x(n) = x_{h,i}$ for a node $(h, i) \in T_n$ whose value $f(x_{h,i})$ is the largest among the nodes of $T_n$.

DOO returns the point $x(n)$. Ties are broken arbitrarily: a run is any sequence of trees and point that follow these
rules, and the results on DOO hold for every run.

In the formal statement, a run is given by the expanded nodes $e_0, \dots, e_{n-1}$ and the returned node $r$. The
trees are those obtained from $\{(0, 0)\}$ by expanding $e_0, e_1, \dots$ in turn: $T_0 = \{(0, 0)\}$ and $T_{t+1}$ is
$T_t$ with the $K$ children of $e_t$ added. For $t < n$, $e_t$ is a leaf of $T_t$ whose b-value is the largest among the
leaves of $T_t$; the node $r \in T_n$ has the largest value among the nodes of $T_n$, and $x(n)$ is its center.

The sources start from $T_1 = \{(0, 0)\}$ and return the best node of $T_n$ after rounds $t = 1, \dots, n$; here
$T_t$ is the tree after $t$ expansions, and $n$ is the number of expansions, as in the analysis of the sources.

## Sources

- R. Munos, *Optimistic optimization of a deterministic function without the knowledge of its smoothness*, Advances
  in Neural Information Processing Systems 24 (NeurIPS 2011), Section 3.1 and Figure 1.
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129 (HAL hal-00747575v5,
  <https://hal.science/hal-00747575v5>), Section 3.3 and Figure 3.6.
