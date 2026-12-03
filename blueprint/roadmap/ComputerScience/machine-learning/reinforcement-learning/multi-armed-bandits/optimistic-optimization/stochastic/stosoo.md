# Stochastic simultaneous optimistic optimization (StoSOO)

Let $(X_{h,i}, x_{h,i})$ be a [hierarchical partition](../hierarchical-partition.md) of a set $\mathcal X$ with
branching factor $K$, and fix a reward sequence $(y_j)_{j \ge 0}$ in $[0, 1]$: the evaluation number $j + 1$ receives
the reward $y_j$. In the sources, the rewards come from [noisy evaluations](noisy-evaluations.md) of the function to
optimize at the evaluated points, one way to supply them. StoSOO has four parameters: the number $k \ge 1$
of evaluations of a point before its node is expanded, the maximal depth $H \ge 0$, the budget $n$ (the number of
evaluations) and a confidence level $\delta \in (0, 1)$; it is also given a fixed rule to break ties, such as the
lexicographically smallest node $(h, i)$ (smallest depth, then smallest index). Let $P_H$ be the finite set of the
centers $x_{h,i}$ of the nodes of depth $h \le H$, and $m_H = \lvert P_H \rvert$ its cardinality. The budget satisfies

$$
k + 1 \le n \le k\, m_H.
$$

StoSOO keeps an [exploration tree](../exploration-trees.md) $T$ and evaluates only centers of its nodes. For a node
$(h, i)$, let $T_{h,i}$ be the number of evaluations made so far at the point $x_{h,i}$ and, when $T_{h,i} \ge 1$, let
$\hat\mu_{h,i}$ be the average of their rewards. The *b-value* of a node is

$$
b_{h,i} = \hat\mu_{h,i} + \Big(\frac{\log(nk/\delta)}{2 T_{h,i}}\Big)^{1/2} \quad \text{if } T_{h,i} \ge 1, \qquad
b_{h,i} = +\infty \quad \text{if } T_{h,i} = 0,
$$

where the power $1/2$ is a real power. StoSOO starts from $T = \{(0, 0)\}$ and $t = 1$, and repeats *sweeps* while
$t \le n$. A sweep does the following.

1. Set $v_{\max} = 0$ and $h_{\mathrm{top}} = \min(\operatorname{depth}(T), H)$, for the current $T$.
2. For $h = 0, 1, \dots, h_{\mathrm{top}}$, in this order, if $t \le n$ and $T$ has leaves of depth $h$: choose one,
   $(h, i)$, whose b-value is the largest among them. If $b_{h,i} \ge v_{\max}$: set $v_{\max} = b_{h,i}$, then
   evaluate $x_{h,i}$ and set $t = t + 1$ if $T_{h,i} < k$, and expand $(h, i)$ otherwise; if $b_{h,i} < v_{\max}$, do
   nothing at this depth.

After $n$ evaluations, when $t = n + 1$, StoSOO returns the center $x(n)$ of an expanded node whose average
$\hat\mu_{h,j}$ is the largest among the expanded nodes. All choices follow the tie-breaking rule. Given the rewards
of its evaluations, a *run* of StoSOO is a sequence of evaluations and expansions that follows these rules, makes $n$
evaluations and returns a point.

The rule to break ties chooses a node in each nonempty finite set of nodes. The count $T_{h,i}$ is the number of
evaluations made at nodes whose center is $x_{h,i}$, and $\hat\mu_{h,i}$ the average of their rewards. A run is read as
a sequence of steps: each step is the start of a sweep or one depth $h$ of a sweep, and the state after $j$ steps
consists of the tree, the position in the current sweep, $v_{\max}$ and the list of the nodes whose centers have been
evaluated, in order. The run ends with the step that makes the evaluation $n$. It consists of the list of the
evaluations and expansions of its steps, in order, and of the returned point $x(n)$, the center of the expanded node of
largest average that the rule to break ties chooses; the final tree is required to have an expanded node, which
follows from $k + 1 \le n$, as the root, the only leaf until it is expanded, is evaluated at most $k$ times before its
expansion. Depths and indices are counted from $0$, as in the hierarchical partition.

This is the algorithm of the monograph's Figure 4.8 with the constant depth function $h_{\max}(t) = H$, the parameter
$\eta = n\delta/k$, for which its b-values (4.3), $\hat\mu + (\log(n^2/\eta)/(2T))^{1/2}$, are those above, and a
budget in the range above; the range of depths of a sweep is the bound of its loop, fixed when the sweep starts.
Algorithm 1 of the 2013 paper, which introduced StoSOO, uses b-values of the same form,
$\hat\mu_{h,i} + (\log(nk/\delta)/(2T_{h,i}))^{1/2}$, with $T_{h,i}$ the number of times the node $(h, i)$ has been
sampled, where the count here is the number of evaluations at its center $x_{h,i}$. Algorithm 1 also starts from
$t = 0$ and runs while $t \le n$, starts each sweep with $b_{\max} = -\infty$, updates $b_{\max}$ only when it
expands a node, and returns the node of largest average among the expanded nodes of largest depth.

## Sources

- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129 (HAL hal-00747575v5,
  <https://hal.science/hal-00747575v5>), Section 4.2, equation (4.3) and Figure 4.8, the algorithm stated above.
- M. Valko, A. Carpentier and R. Munos, *Stochastic simultaneous optimistic optimization*, Proceedings of the 30th
  International Conference on Machine Learning (ICML 2013), PMLR 28, <https://proceedings.mlr.press/v28/valko13.html>,
  Section 3.2, equation (4) and Algorithm 1, where StoSOO was introduced.
