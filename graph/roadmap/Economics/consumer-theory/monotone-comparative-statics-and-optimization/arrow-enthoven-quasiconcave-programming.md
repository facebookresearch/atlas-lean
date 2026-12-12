# Arrow–Enthoven Quasiconcave Programming Theorem

Arrow and Enthoven extended the sufficiency half of the Karush–Kuhn–Tucker theory from concave to quasiconcave programs: when the objective and the constraint functions are only quasiconcave, a Karush–Kuhn–Tucker point is still a global maximum under any one of four mild extra conditions.

## Statement

A function $\varphi$ on $\mathbb{R}^n_{+}$ is **quasiconcave** if its upper level sets $\lbrace x : \varphi(x) \ge c \rbrace$ are convex for every $c \in \mathbb{R}$. Consider the problem

$$\text{maximize } f(x) \quad \text{subject to} \quad g_k(x) \ge 0 \ (k = 1, \dots, m), \quad x \ge 0,$$

where $f, g_1, \dots, g_m$ are quasiconcave on $\mathbb{R}^n_{+}$ and differentiable on an open set containing $\mathbb{R}^n_{+}$. Let $L(x, \lambda) = f(x) + \sum_{k=1}^{m} \lambda_k\, g_k(x)$, and suppose that $x^0 \in \mathbb{R}^n_{+}$ and $\lambda^0 \in \mathbb{R}^m_{+}$ satisfy the Karush–Kuhn–Tucker conditions (compare [Karush–Kuhn–Tucker conditions with mixed constraints](../../../Analysis/convex-analysis-and-variations/first-order-conditions-for-convexity/karush-kuhn-tucker-mixed.md))

$$\frac{\partial L}{\partial x_j}(x^0, \lambda^0) \le 0, \qquad x^0_j\, \frac{\partial L}{\partial x_j}(x^0, \lambda^0) = 0 \qquad (j = 1, \dots, n),$$

$$g_k(x^0) \ge 0, \qquad \lambda^0_k\, g_k(x^0) = 0 \qquad (k = 1, \dots, m).$$

Then $x^0$ maximizes $f$ over the feasible set provided at least one of the following holds:

1. $\partial f / \partial x_j (x^0) < 0$ for some $j$;
2. $\partial f / \partial x_j (x^0) > 0$ for some $j$ such that $x_j > 0$ at some feasible point $x$;
3. $\nabla f(x^0) \ne 0$ and $f$ is twice differentiable in a neighborhood of $x^0$;
4. $f$ is concave.

## Depends on

- [Karush–Kuhn–Tucker conditions with mixed constraints](../../../Analysis/convex-analysis-and-variations/first-order-conditions-for-convexity/karush-kuhn-tucker-mixed.md)

## Proof depends on

- [Karush–Kuhn–Tucker conditions with mixed constraints](../../../Analysis/convex-analysis-and-variations/first-order-conditions-for-convexity/karush-kuhn-tucker-mixed.md)

## Expansion

A proof must establish the following steps.

1. (First-order bound.) For every feasible $x$, $\nabla f(x^0) \cdot (x - x^0) \le 0$. For each $k$ with $\lambda^0_k > 0$, complementary slackness gives $g_k(x^0) = 0 \le g_k(x)$, and quasiconcavity of the differentiable $g_k$ gives $\nabla g_k(x^0) \cdot (x - x^0) \ge 0$; the sign conditions on $\partial L / \partial x_j$ give $\nabla_x L(x^0, \lambda^0) \cdot (x - x^0) \le 0$, and the bound follows.
2. (Quasiconcave objective.) For a differentiable quasiconcave $f$, $f(x) \ge f(x^0)$ implies $\nabla f(x^0) \cdot (x - x^0) \ge 0$.
3. (Contradiction under each condition.) Suppose a feasible $x^1$ has $f(x^1) > f(x^0)$. Under condition 1, the point $x^1 + \varepsilon e_j$ still has value above $f(x^0)$ for small $\varepsilon > 0$, and step 2 applied to it contradicts step 1 at $x^1$. Under condition 2, use convexity of the feasible set to move $x^1$ to a feasible point with positive $j$-th coordinate and value above $f(x^0)$, then argue with $x^1 - \varepsilon e_j$ in the same way. Under condition 3, use the second-order behavior of $f$ near $x^0$ to exclude the remaining case $\nabla f(x^0) \cdot (x^1 - x^0) = 0$. Under condition 4, concavity gives $f(x) \le f(x^0) + \nabla f(x^0) \cdot (x - x^0) \le f(x^0)$ directly.

## Sources

- Kenneth J. Arrow and Alain C. Enthoven, "Quasi-Concave Programming", *Econometrica* 29(4):779–800, 1961, [doi:10.2307/1911819](https://doi.org/10.2307/1911819).
