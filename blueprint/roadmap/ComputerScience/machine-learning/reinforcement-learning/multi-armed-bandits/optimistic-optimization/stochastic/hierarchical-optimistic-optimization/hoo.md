# Hierarchical optimistic optimization (HOO)

Let $(P_{h,i})$ be a [tree of coverings](../trees-of-coverings/tree-of-coverings.md) of a measurable space $\mathcal X$,
and let $\nu_1$ and $\rho$ be real numbers. HOO is also given a *tie-breaking rule*, which chooses one of the two
children of a node, and, for each round $n \ge 1$, a *point kernel* $\kappa_n$, a probability kernel that maps a
[history](../strategies-and-interaction/history.md) of length $n - 1$ and a node $(h, i)$, the nodes carrying the
σ-algebra of all their subsets, to a
[probability measure](../../../../../../../Probability/foundations/probability-measures/is-probability-measure.md) on
$\mathcal X$ with $\kappa_n(\cdot, (h, i))(P_{h,i}) = 1$ (for example the point mass at a point chosen in advance in
each region).

HOO plays one node per round. After the rounds $1, \dots, n$, with played nodes $(H_t, I_t)$ and rewards $Y_t$, it keeps
the finite set $\mathcal T_n = \{(0, 1)\} \cup \{(H_t, I_t) : 1 \le t \le n\}$, with $\mathcal T_0 = \{(0, 1)\}$, the
[U-values](u-value-of-a-node.md) $U_{h,i}(n)$ given by $\nu_1$, $\rho$ and the played nodes and rewards, and the
[B-values](b-value-of-a-node.md) $B_{h,i}(n)$ for $\mathcal T_n$ and these U-values. In round $n \ge 1$, HOO starts at
the root $(0, 1)$ and, as long as the current node belongs to $\mathcal T_{n-1}$, moves to its child of larger B-value
$B_{\cdot}(n - 1)$, the tie-breaking rule choosing between two children of equal B-value. As $\mathcal T_{n-1}$ is
finite and each move increases the depth by one, it reaches a node outside $\mathcal T_{n-1}$: the node $(H_n, I_n)$
*played* in round $n$. HOO then draws the point $X_n$ from $\kappa_n(\eta, (H_n, I_n))$, where
$\eta = (X_1, Y_1, \dots, X_{n-1}, Y_{n-1})$ is the history of the earlier points and of their rewards in $[0, 1]$.

## Remarks

When HOO interacts with [noisy evaluations](../noisy-evaluations.md) of a function, the reward $Y_n$ is that of an
evaluation at $X_n$. Point kernels exist only when every region is nonempty. The node $(H_n, I_n)$ depends only on
$\nu_1$, $\rho$, the tie-breaking rule and the rewards $Y_1, \dots, Y_{n-1}$, not on the points $X_1, \dots, X_{n-1}$.
In the formal statement, HOO is the law $\kappa_n(\eta, (H_n, I_n))$ of the point $X_n$ given the history $\eta$ of the
first $n - 1$ rounds, for every $n \ge 1$; the tie-breaking rule chooses at each node $(h, i)$ a fixed child, the one it
takes on a tie; rounds and indices are counted from $0$, the node $(h, i)$ being stored as $(h, i - 1)$.

The source takes $\nu_1 > 0$ and $0 < \rho < 1$, breaks ties at random and lets the choice of $X_n$ in the region be
arbitrary; its analysis does not depend on these choices. The source's definition of a tree of coverings does not
require the regions to be nonempty, but its algorithm chooses a point in the region of the node played, and its
analysis assumes geometrically shrinking regions, which are
[nonempty](../geometrically-shrinking-regions-are-nonempty.md).

## Sources

- S. Bubeck, R. Munos, G. Stoltz and Cs. Szepesvári, *X-armed bandits*, Journal of Machine Learning Research 12 (2011),
  1655–1695, <https://jmlr.org/papers/v12/bubeck11a.html>, Section 3, Algorithm 1, the time-indexed tree
  $\mathcal T_n = \mathcal T_{n-1} \cup \{(H_n, I_n)\}$ and equation (3).
- R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to Optimization and Planning*,
  Foundations and Trends in Machine Learning 7(1), 2014, 1–129 (HAL hal-00747575v5,
  <https://hal.science/hal-00747575v5>), Section 3.4.2, equation (3.12) and Figure 3.10.
