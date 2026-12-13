# Mirrlees's optimal nonlinear income taxation theorem

Work in the [Mirrlees income-tax economy](mirrlees-income-tax-economy.md), with skill set $N$, utility $u(x, y)$ of consumption $x > 0$ and labor $y \in [0, 1)$, and earnings $z = n y \in [0, n)$. Assume Mirrlees's regularity conditions: $u$ is twice continuously differentiable on $(0, \infty) \times [0, 1)$ with $u_x > 0 > u_y$, strictly concave, tends to $-\infty$ as $x \downarrow 0$ or $y \uparrow 1$, consumption is a normal good, and the indifference curves of skill types in the $(z, x)$ plane satisfy the single-crossing condition (Mirrlees's Assumption (B): $-y u_y / u_x$ is strictly increasing in $y$ for each $x > 0$, so at each bundle a higher-skill individual requires less extra consumption to earn an extra unit of income). Then:

1. **Incentive compatibility.** An incentive-compatible allocation $n \mapsto (x(n), z(n))$ with $x(n) > 0$ and $0 \le z(n) < n$ has $z$ and $x$ nondecreasing in $n$, satisfies $\sup_{n \in [a, b]} z(n)/n < 1$ on every compact subinterval $[a, b] \subseteq N$, and its utility profile $U(n) = u(x(n), z(n)/n)$ is locally absolutely continuous on $N$ (absolutely continuous when $N$ is compact) with

    $$
    U'(n) = -\frac{z(n)}{n^2} \, u_y\left(x(n), \frac{z(n)}{n}\right) \quad \text{for almost every } n \in N.
    $$

2. **Bounds on marginal rates.** When the skill set $N = [n_0, n_1] \subseteq (0, \infty)$ is compact, if the tax schedule $T$ generates an optimal allocation $(x, z)$ whose earnings profile $z$ is continuous and piecewise continuously differentiable with piecewise continuous derivative, then for almost every skill type $n \in N$ with $z(n) > 0$ at which $T$ is differentiable at $z(n)$,

    $$
    0 \le T'(z(n)) \le 1.
    $$

The first part turns the government's problem into an optimal control problem in which $n$ plays the role of time and $U$ is the state; the second is the conclusion Mirrlees (1971) draws from the necessary conditions of that problem: when the government observes earnings but not skill, an optimal schedule never sets a negative marginal rate or a marginal rate above one.

## Depends on

- [Mirrlees income-tax economy](mirrlees-income-tax-economy.md)

## Informally uses

- [Pontryagin maximum principle](../../../Analysis/convex-analysis-and-variations/pontryagin-maximum-principle/pontryagin-maximum-principle.md)

## Expansion

The proof has three steps.

1. Show that under single crossing, incentive compatibility implies that $z$ and $x$ are nondecreasing (Mirrlees 1971, Section 4, Theorem 1, pp. 182–183). On any compact subinterval $[a, b] \subseteq N$, $x(n) \le x(b) < \infty$ and incentive compatibility gives $u(x(b), z(n)/n) \ge u(x(n), z(n)/n) \ge u(x(a), z(a)/n) \ge u(x(a), z(a)/a) > -\infty$; since $u(x(b), y) \to -\infty$ as $y \uparrow 1$, there is $\bar y < 1$ with $z(n) \le \bar y n$ for all $n \in [a, b]$. Thus for $m$ close to $n$ both $z(m) < n$ and $z(n) < m$ hold, local incentive compatibility is two-sided, and comparing neighboring types yields local absolute continuity and the envelope formula for $U$.
2. Write the government's problem on $N = [n_0, n_1]$ as maximizing $\int_{n_0}^{n_1} \Psi(U(n)) f(n) \, dn$ subject to the state equation $U' = -(z/n^2) u_y$, the monotonicity constraint $z' = \zeta$ with control $\zeta \ge 0$, and the integral resource constraint $\int_{n_0}^{n_1} (z - x) f \, dn \ge \bar R$. Apply the finite-horizon Pontryagin maximum principle with an integral constraint and free left and right endpoints for $(U, z)$ (used informally here, since part 1 of the linked [Pontryagin maximum principle](../../../Analysis/convex-analysis-and-variations/pontryagin-maximum-principle/pontryagin-maximum-principle.md) fixes the initial state; see Mirrlees 1971, Section 4, Theorem 2, pp. 183–184, for the variational necessary conditions including bunching intervals and jump discontinuities of $z$) to obtain a constant resource multiplier and a costate for $U$ satisfying zero transversality at both endpoints.
3. Because $x(n) > 0$ and $0 < z(n) < n$ are interior whenever $z(n) > 0$, individual utility maximization gives the first-order equality $1 - T'(z) = -u_y / (n u_x)$, whose right side is positive because $u_x > 0 > u_y$, so $T' < 1$; then use the signs of the costate and the resource multiplier from step 2 to show that $T' \ge 0$.

## Sources

- J. A. Mirrlees, "An Exploration in the Theory of Optimum Income Taxation", *The Review of Economic Studies* 38(2):175–208, 1971, [doi:10.2307/2296779](https://doi.org/10.2307/2296779); Section 2 (pp. 176–177) for the domain and boundary conditions on $u$, Section 4, Assumption (B) and Theorem 1 (pp. 182–183) for part 1, Theorem 2 (pp. 183–184) for the necessary conditions with bunching and jumps, and Section 5, Proposition 3, for the sign of the marginal rate.
