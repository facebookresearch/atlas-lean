# Mirror-prox for convex-concave saddle points

Let $E_x, E_y$ be real normed spaces, $X \subseteq E_x$, $Y \subseteq E_y$ convex, and $f$ a real function on $E_x \times E_y$. Let $F(x, y)(a, b) = F_x(x, y)(a) - F_y(x, y)(b)$ on $E_x \times E_y$ (with the max norm), where $F_x$ and $F_y$ satisfy the first-order inequalities

$$
f(x', y) \ge f(x, y) + F_x(x, y)(x' - x), \qquad f(x, y') \le f(x, y) + F_y(x, y)(y' - y)
$$

for $(x, y) \in X \times Y$, $x' \in X$, $y' \in Y$ (for differentiable $f$ convex in $x$ and concave in $y$, the partial derivatives, so that $F = (\partial_x f, -\partial_y f)$). No separate convexity–concavity of $f$ is assumed: these inequalities, applied at the averages, already give Jensen's inequality in each variable. Let $F$ be $L$-Lipschitz on $Z = X \times Y$, $\omega$ satisfy the strong-convexity bound $V_p(q) \ge \frac{\alpha}{2}\|q - p\|^2$ on $Z$ (no sign condition on $\alpha$ is needed), $0 < \gamma$ with $\gamma L \le \alpha$, and let $z_t, w_t \in Z$ satisfy the optimality conditions of the mirror-prox steps. Then for $N \ge 1$ the average $(\bar x_N, \bar y_N) = \frac1N\sum_{t<N} w_t$ satisfies

$$
f(\bar x_N, y) - f(x, \bar y_N) \le \frac{V_{z_0}(x, y)}{\gamma N} \qquad \text{for all } x \in X,\ y \in Y .
$$

The proof bounds $F(w_t)(w_t - (x, y)) \ge f(x_t, y) - f(x, y_t)$ at each leading point $w_t = (x_t, y_t)$, sums with the [telescoped bound](mirror-prox-sum-le.md), and applies Jensen's inequality in each variable, obtained from the first-order inequalities at the averages $\bar x_N \in X$ and $\bar y_N \in Y$.

## Sources

- A. Nemirovski, *Prox-method with rate of convergence O(1/t) for variational inequalities with Lipschitz continuous monotone operators and smooth convex-concave saddle point problems*, SIAM J. Optim. 15(1) (2004), 229–251; author PDF at <https://www2.isye.gatech.edu/~nemirovs/SIOPT_042562-1.pdf>, Section 2, Proposition 2.2(ii), the bound on $\epsilon_f$ with $\epsilon_t = 0$, for constant steps and the iteration that always performs both prox steps; the source's setting, $f$ continuously differentiable and convex–concave on convex compact $X$ and $Y$ with $\alpha > 0$, is a special case.
