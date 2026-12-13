# Mirrlees's optimal nonlinear income taxation theorem

Work in the [Mirrlees income-tax economy](mirrlees-income-tax-economy.md), with skill set $N$, utility $u(x, y)$ of consumption $x$ and labor $y$, and earnings $z = n y$. Assume Mirrlees's regularity conditions: $u$ is twice continuously differentiable, increasing in $x$, decreasing in $y$ and concave, consumption is a normal good, and the indifference curves of skill types in the $(z, x)$ plane satisfy the single-crossing condition that at each bundle, a higher-skill individual requires less extra consumption to earn an extra unit of income. Then:

1. **Incentive compatibility.** An incentive-compatible allocation $n \mapsto (x(n), z(n))$ with nonnegative earnings $z(n) \ge 0$ has $z$ nondecreasing in $n$, and its utility profile $U(n) = u(x(n), z(n)/n)$ is locally absolutely continuous on $N$ (absolutely continuous when $N$ is compact) with

    $$
    U'(n) = -\frac{z(n)}{n^2} \, u_y\left(x(n), \frac{z(n)}{n}\right) \quad \text{for almost every } n \in N.
    $$

2. **Bounds on marginal rates.** When the skill set $N = [n_0, n_1] \subseteq (0, \infty)$ is compact, if the tax schedule $T$ generates an optimal allocation $(x, z)$, then for almost every skill type $n \in N$ with $z(n) > 0$ at which $T$ is differentiable at $z(n)$,

    $$
    0 \le T'(z(n)) \le 1.
    $$

The first part turns the government's problem into an optimal control problem in which $n$ plays the role of time and $U$ is the state; the second is the conclusion Mirrlees (1971) draws from the necessary conditions of that problem: when the government observes earnings but not skill, an optimal schedule never sets a negative marginal rate or a marginal rate above one.

## Depends on

- [Mirrlees income-tax economy](mirrlees-income-tax-economy.md)

## Proof depends on

- [Pontryagin maximum principle](../../../Analysis/convex-analysis-and-variations/pontryagin-maximum-principle/pontryagin-maximum-principle.md)

## Expansion

The proof has three steps.

1. Show that under single crossing, incentive compatibility is equivalent to monotonicity of $z$ together with the envelope condition for $U$, by comparing the utility each type gets from neighboring types' bundles.
2. Write the government's problem as maximizing $\int_N \Psi(U(n)) f(n) \, dn$ subject to the state equation $U' = -(z/n^2) u_y$, the monotonicity constraint, written as $z' = \zeta$ with control $\zeta \ge 0$, and the resource constraint $\int_N (z - x) f \, dn \ge \bar R$, an integral constraint. On the compact interval $N = [n_0, n_1]$, fix the optimal initial value $U(n_0)$ to apply part 1 of the linked [Pontryagin maximum principle](../../../Analysis/convex-analysis-and-variations/pontryagin-maximum-principle/pontryagin-maximum-principle.md) with an integral constraint (obtaining a constant resource multiplier and a costate for $U$), and use optimality with respect to the free left endpoint $U(n_0)$ to deduce the left-endpoint transversality condition $\lambda(n_0) = 0$ (which part 1 of the linked page does not state for a free initial state).
3. Read the marginal tax rate from the individual's first-order condition, $1 - T'(z) = -u_y / (n u_x)$, whose right side is positive because $u_x > 0 > u_y$, so $T' < 1$; then use the signs of the costate and the resource multiplier from step 2 to show that $T' \ge 0$.

## Sources

- J. A. Mirrlees, "An Exploration in the Theory of Optimum Income Taxation", *The Review of Economic Studies* 38(2):175–208, 1971, [doi:10.2307/2296779](https://doi.org/10.2307/2296779); Section 4, Theorem 1, for part 1, and Section 5, Proposition 3, for the sign of the marginal rate.
