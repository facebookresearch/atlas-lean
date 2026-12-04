# Weighted analytic center and self-dual weighted analytic center

Let $A$ be an $m \times n$ real matrix of full row rank, $b \in \mathbb{R}^m$ and $w \in \mathbb{R}^n$ with $w \ge 0$. A *weighted analytic center* is an optimal solution of

$$\text{maximize } \sum_{j : w_j > 0} w_j \log x_j \quad\text{subject to}\quad Ax = b, \quad x \ge 0.$$

Now let $1 \le l \le m$, let $b = (e, 0)$ with $e \in \mathbb{R}^l$ the vector of ones, and put weights only on the first $l$ variables. A *self-dual weighted analytic center* is a point $x$ together with $y \in \mathbb{R}^m$ and $s \in \mathbb{R}^n$ such that

$$s_j x_j = y_j \ (j \le l), \qquad s_j x_j = 0 \ (j > l), \qquad s = A^{\top} y, \qquad Ax = b, \qquad x, s \ge 0.$$

These are the Karush–Kuhn–Tucker conditions of the program above with weights $w_j = y_j$ for $j \le l$ and $w_j = 0$ for $j > l$, with $y$ the multipliers of the equality constraints, so the weights equal the multipliers of the first $l$ constraints.

## Depends on

None.

## Proof depends on

None.

## Sources

- Y. Ye, "A path to the Arrow–Debreu competitive market equilibrium", *Mathematical Programming*, <https://doi.org/10.1007/s10107-006-0065-5>: Section 2.1, problem (2) and conditions (3), and Section 3.1, problem (16), conditions (17) and the definition after Theorem 4. Locators are to the author's revised manuscript dated February 20, 2004 (revised July 15, 2005), by its page numbers; the published pagination was not checked. Pages 4–5 and 15.
