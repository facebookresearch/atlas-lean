# Mirrlees's Optimal Nonlinear Income Taxation Theorem

Mirrlees (1971) solved the problem of choosing an income tax schedule when the government observes earnings but not the skill that produced them. The analysis reduces the choice of a schedule to the choice of an incentive-compatible allocation, and shows that an optimal schedule never sets a negative marginal rate or a marginal rate above one.

## Statement

Work in the Mirrlees income-tax economy of [Models of Optimal Taxation in General Equilibrium](optimal-taxation-general-equilibrium-models.md), with skill set $N$, utility $u(x, y)$ of consumption $x$ and labor $y$, and earnings $z = n y$. Assume Mirrlees's regularity conditions: $u$ is twice continuously differentiable, increasing in $x$, decreasing in $y$ and concave, consumption is a normal good, and the indifference curves of skill types in the $(z, x)$ plane satisfy the single-crossing condition that at each bundle, a higher-skill individual requires less extra consumption to earn an extra unit of income. Then:

1. **Incentive compatibility.** An incentive-compatible allocation $n \mapsto (x(n), z(n))$ with nonnegative earnings $z(n) \ge 0$ has $z$ nondecreasing in $n$, and its utility profile $U(n) = u(x(n), z(n)/n)$ is locally absolutely continuous on $N$ (absolutely continuous when $N$ is compact) with

    $$
    U'(n) = -\frac{z(n)}{n^2} \, u_y\left(x(n), \frac{z(n)}{n}\right) \quad \text{for almost every } n \in N.
    $$

2. **Bounds on marginal rates.** If the tax schedule $T$ implements an optimal allocation $(x, z)$, then for almost every skill type $n \in N$ with $z(n) > 0$ at which $T$ is differentiable at $z(n)$,

    $$
    0 \le T'(z(n)) \le 1.
    $$

The first part turns the government's problem into an optimal control problem in which $n$ plays the role of time and $U$ is the state; the second is the conclusion Mirrlees draws from the necessary conditions of that problem.

## Depends on

- [Models of Optimal Taxation in General Equilibrium](optimal-taxation-general-equilibrium-models.md)

## Proof depends on

- [Karush–Kuhn–Tucker Conditions](../../../Analysis/convex-analysis-and-variations/first-order-conditions-for-convexity/karush-kuhn-tucker-mixed.md)

## Expansion

The proof has three steps.

1. Show that under single crossing, incentive compatibility is equivalent to monotonicity of $z$ together with the envelope condition for $U$, by comparing the utility each type gets from neighboring types' bundles.
2. Write the government's problem as maximizing $\int_N G(U(n)) f(n) \, dn$ subject to the state equation $U' = -(z/n^2) u_y$, the monotonicity constraint and the resource constraint, and apply Pontryagin's maximum principle with a multiplier for the resource constraint, as Mirrlees does.
3. Read the marginal tax rate from the individual's first-order condition, $1 - T'(z) = -u_y / (n u_x)$, and use the signs of the costate and the resource multiplier from step 2 to show that this ratio lies in $[0, 1]$.

The expansion needs a page on Pontryagin's maximum principle for control problems with an integral constraint, which step 2 uses; the Karush–Kuhn–Tucker conditions listed above do not cover this control problem.

## Sources

- J. A. Mirrlees, "An Exploration in the Theory of Optimum Income Taxation", *The Review of Economic Studies* 38(2):175–208, 1971, [doi:10.2307/2296779](https://doi.org/10.2307/2296779).
