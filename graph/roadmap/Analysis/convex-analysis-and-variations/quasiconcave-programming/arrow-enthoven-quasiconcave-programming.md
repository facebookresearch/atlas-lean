# Arrow–Enthoven quasiconcave programming theorem

A function $\varphi$ on $\mathbb{R}^n_{+}$ is **quasiconcave** if its upper level sets $\lbrace x : \varphi(x) \ge c \rbrace$ are convex for every $c \in \mathbb{R}$. Consider the problem

$$\text{maximize } f(x) \quad \text{subject to} \quad g_k(x) \ge 0 \ (k = 1, \dots, m), \quad x \ge 0,$$

where $f, g_1, \dots, g_m$ are quasiconcave on $\mathbb{R}^n_{+}$ and differentiable on an open set containing $\mathbb{R}^n_{+}$. Let $L(x, \lambda) = f(x) + \sum_{k=1}^{m} \lambda_k\, g_k(x)$, and suppose that $x^0 \in \mathbb{R}^n_{+}$ and $\lambda^0 \in \mathbb{R}^m_{+}$ satisfy the Karush–Kuhn–Tucker conditions

$$\frac{\partial L}{\partial x_j}(x^0, \lambda^0) \le 0, \qquad x^0_j\, \frac{\partial L}{\partial x_j}(x^0, \lambda^0) = 0 \qquad (j = 1, \dots, n),$$

$$g_k(x^0) \ge 0, \qquad \lambda^0_k\, g_k(x^0) = 0 \qquad (k = 1, \dots, m).$$

Then $x^0$ maximizes $f$ over the feasible set provided at least one of the following holds:

1. $\partial f / \partial x_j (x^0) < 0$ for some $j$;
2. $\partial f / \partial x_j (x^0) > 0$ for some $j$ such that $x_j > 0$ at some feasible point $x$;
3. $\nabla f(x^0) \ne 0$ and $f$ is twice differentiable in a neighborhood of $x^0$;
4. $f$ is concave.

## Remarks

The theorem extends the sufficiency half of the Karush–Kuhn–Tucker theory from concave to quasiconcave programs. It is the quasiconcave analogue of [Convex KKT conditions are sufficient](../optimality-conditions-duality-and-subdifferentials/is-min-on-of-karush-kuhn-tucker-convex.md), which assumes a convex program; here the objective and the $g_k$ are only quasiconcave, and condition 4 is handled directly in step 3 below. For differentiable functions on an open convex domain, the first-order condition used in steps 1 and 2 is an exact equivalence; see [First-order characterization of differentiable quasiconcave functions](differentiable-quasiconcave-first-order-characterization.md).

## Proof depends on

- [First-order condition for convexity](../optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/add-fderiv-le-of-convex-on.md)

## Expansion

A proof must establish the following steps.

1. (First-order bound.) For any function $\varphi$ quasiconcave on $\mathbb{R}^n_{+}$ and differentiable on an open set containing $\mathbb{R}^n_{+}$, if $x, x^0 \in \mathbb{R}^n_{+}$ satisfy $\varphi(x) \ge \varphi(x^0)$, then $\varphi\bigl(x^0 + t(x - x^0)\bigr) \ge \varphi(x^0)$ for all $t \in [0, 1]$ because $\mathbb{R}^n_{+}$ is convex, and differentiating at $t = 0^{+}$ yields $\nabla \varphi(x^0) \cdot (x - x^0) \ge 0$. Applying this to each $g_k$ with $\lambda^0_k > 0$, complementary slackness gives $g_k(x^0) = 0 \le g_k(x)$ for every feasible $x$, hence $\nabla g_k(x^0) \cdot (x - x^0) \ge 0$; the sign conditions on $\partial L / \partial x_j$ give $\nabla_x L(x^0, \lambda^0) \cdot (x - x^0) \le 0$, and therefore $\nabla f(x^0) \cdot (x - x^0) \le 0$.
2. (Quasiconcave objective.) By the same segment-derivative argument applied to $f$, $f(x) \ge f(x^0)$ implies $\nabla f(x^0) \cdot (x - x^0) \ge 0$.
3. (Contradiction under each condition.) Suppose a feasible $x^1$ has $f(x^1) > f(x^0)$. Under condition 1, the point $x^1 + \varepsilon e_j$ still has value above $f(x^0)$ for small $\varepsilon > 0$, and step 2 applied to it contradicts step 1 at $x^1$. Under condition 2, use convexity of the feasible set to move $x^1$ to a feasible point with positive $j$-th coordinate and value above $f(x^0)$, then argue with $x^1 - \varepsilon e_j$ in the same way. Under condition 3, use the second-order behavior of $f$ near $x^0$ to exclude the remaining case $\nabla f(x^0) \cdot (x^1 - x^0) = 0$. Under condition 4, [First-order condition for convexity](../optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/add-fderiv-le-of-convex-on.md) applied to $-f$ on $\mathbb{R}^n_{+}$ gives $f(x) \le f(x^0) + \nabla f(x^0) \cdot (x - x^0) \le f(x^0)$ directly.

## Sources

- Kenneth J. Arrow and Alain C. Enthoven, "Quasi-Concave Programming", *Econometrica* 29(4):779–800, 1961, [doi:10.2307/1911819](https://doi.org/10.2307/1911819), Theorem 1.
