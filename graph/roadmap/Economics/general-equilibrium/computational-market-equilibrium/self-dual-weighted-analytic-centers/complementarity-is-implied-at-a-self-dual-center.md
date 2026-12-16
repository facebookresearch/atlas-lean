# Complementarity is implied at a self-dual center

In the setting of [weighted analytic center and self-dual weighted analytic center](weighted-analytic-center.md), with $b = (e, 0)$ and $e \in \mathbb{R}^l$, let $x, s \in \mathbb{R}^n$ and $y \in \mathbb{R}^m$ satisfy

$$s_j x_j = y_j \ (j \le l), \qquad s = A^{\top} y, \qquad Ax = b, \qquad x, s \ge 0.$$

**Theorem.** Then $s_j x_j = 0$ for every $j > l$, so $(x, y, s)$ is a self-dual weighted analytic center.

**Proof.** Since $s = A^{\top} y$ and $Ax = b$,

$$s^{\top} x = y^{\top} A x = y^{\top} b = \sum_{i \le l} y_i.$$

Hence

$$\sum_{j > l} s_j x_j = s^{\top} x - \sum_{j \le l} s_j x_j = \sum_{i \le l} y_i - \sum_{j \le l} y_j = 0.$$

Each term $s_j x_j$ is nonnegative, so each is $0$. ∎

## Depends on

- [Weighted analytic center and self-dual weighted analytic center](weighted-analytic-center.md)

## Proof depends on

None.

## Sources

- Y. Ye, "A path to the Arrow–Debreu competitive market equilibrium", *Mathematical Programming*, <https://doi.org/10.1007/s10107-006-0065-5>: Section 3.1, the computation before Corollary 3 and Corollary 3, conditions (18). Locators are to the author's revised manuscript dated February 20, 2004 (revised July 15, 2005), by its page numbers; the published pagination was not checked. Page 18.
