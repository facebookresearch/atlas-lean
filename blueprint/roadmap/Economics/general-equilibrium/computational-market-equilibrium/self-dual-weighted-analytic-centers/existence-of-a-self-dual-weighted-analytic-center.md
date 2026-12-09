# Existence of a self-dual weighted analytic center

In the setting of [weighted analytic center and self-dual weighted analytic center](weighted-analytic-center.md), with $A$ of full row rank and $b = (e, 0)$, assume:

- the feasible set $\{x \ge 0 : Ax = b\}$ is bounded and contains a point $x^0$ with every coordinate positive;
- every $y$ with $A^{\top} y \ge 0$ has $y_1, \dots, y_l \ge 0$.

**Theorem.** There are weights $w_1, \dots, w_l \ge 0$ with $\sum_{j \le l} w_j = 1$ and a self-dual weighted analytic center $(x, y, s)$ with $y_j = w_j$ for $j \le l$.

## Depends on

- [Weighted analytic center and self-dual weighted analytic center](weighted-analytic-center.md)

## Proof depends on

- [Kakutani fixed-point theorem](../../../../Analysis/fixed-point-theory/kakutani-fixed-point-theorem/exists-mem-self.md)

## Proof sketch

A proof must:

- show that, for $w$ in the simplex $\{w \ge 0 : \sum_{j \le l} w_j = 1\}$, the program has an optimal solution and the conditions with weights $w$ are necessary and sufficient for optimality, using boundedness and the positive feasible point;
- show that any solution has $b^{\top} y = \sum_{j \le l} y_j = 1$, since $\sum_j s_j x_j = x^{\top} A^{\top} y = b^{\top} y$, and that the set $\{y : A^{\top} y \ge 0, \ b^{\top} y = 1\}$ is bounded, using $s^{\top} x^0 = 1$ and full row rank;
- conclude that the correspondence sending $w$ to the vectors $(y_1, \dots, y_l)$ of dual solutions maps the simplex into itself, by the second assumption, and has a closed graph and nonempty convex values;
- apply the [Kakutani fixed-point theorem](../../../../Analysis/fixed-point-theory/kakutani-fixed-point-theorem/exists-mem-self.md) on the simplex to obtain $w$ among its own images.

## Sources

- Y. Ye, "A path to the Arrow–Debreu competitive market equilibrium", *Mathematical Programming*, <https://doi.org/10.1007/s10107-006-0065-5>: Section 3.1, Theorem 4 and its proof, which places the weights in the simplex and closes with Kakutani's theorem. Locators are to the author's revised manuscript dated February 20, 2004 (revised July 15, 2005), by its page numbers; the published pagination was not checked. Pages 15–16.
