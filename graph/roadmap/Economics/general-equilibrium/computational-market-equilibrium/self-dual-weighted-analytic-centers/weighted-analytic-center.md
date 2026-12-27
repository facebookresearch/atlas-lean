# Weighted analytic center and self-dual weighted analytic center

Let $A$ be an $m \times n$ real matrix of full row rank, $b \in \mathbb{R}^m$ and $w \in \mathbb{R}^n$ with $w \ge 0$. A *weighted analytic center* is an optimal solution of

$$\text{maximize } \sum_{j : w_j > 0} w_j \log x_j \quad\text{subject to}\quad Ax = b, \quad x \ge 0,$$

that is, a point $x$ with $Ax = b$, $x \ge 0$ and $x_j > 0$ whenever $w_j > 0$, whose objective value is at least that of every point $x'$ with the same three properties. Feasible points with $x_j = 0$ for some $j$ with $w_j > 0$, where the objective is $-\infty$, are not weighted analytic centers; when every feasible point is of that kind, there is none.

Now let $1 \le l \le m$ and $b = (e, 0)$, with $e \in \mathbb{R}^l$ the vector of ones. A *self-dual weighted analytic center* is a point $x$ together with $y \in \mathbb{R}^m$ and $s \in \mathbb{R}^n$ such that

$$s_j x_j = y_j \ (j \le l), \qquad s_j x_j = 0 \ (j > l), \qquad s = A^{\top} y, \qquad Ax = b, \qquad x, s \ge 0.$$

## Remarks

The source's claims beyond the statement above. When the weighted analytic center problem has an optimal solution, the source gives conditions (3) as its optimality conditions, with $y$ and $s$ the Karush–Kuhn–Tucker multipliers, that is, the dual variables and the slacks of the dual linear program (Section 2.1, p. 5). For $b = (e, 0)$ and weights $w_1, \dots, w_l \ge 0$ on the first $l$ variables, it gives conditions (17), the system above with $w_j$ in place of $y_j$, as necessary and sufficient for optimality when the feasible set is bounded and has a nonempty relative interior (Section 3.1, p. 15).

## Sources

- Y. Ye, "A path to the Arrow–Debreu competitive market equilibrium", *Mathematical Programming*, <https://doi.org/10.1007/s10107-006-0065-5>: Section 2.1, problem (2) and conditions (3), and Section 3.1, problem (16), conditions (17) and the definition after Theorem 4. Locators are to the author's revised manuscript dated February 20, 2004 (revised July 15, 2005), by its page numbers; the published pagination was not checked. Pages 4–5 and 15.
