# Mirrlees–Rogerson first-order approach theorem

Consider a [principal–agent moral hazard problem](principal-agent-first-order-model.md) without a further signal and with finitely many outcomes $x_1\lt\dots\lt x_m$, so that $\nu$ is counting measure, with outcome probabilities $p_j(a)\gt 0$ that are twice differentiable in the action $a\in A$, a risk-neutral principal with payoff $x_j-s_j$, and an agent whose utility $u$ over wages is strictly increasing and strictly concave and whose cost of effort is normalized so that her expected utility from a wage schedule $s=(s_1,\dots,s_m)$ and an action $a$ is

$$
U(s,a)=\sum_{j=1}^m p_j(a)\,u(s_j)-a.
$$

If the family $p_j(a)$ satisfies the [monotone likelihood ratio property and the convexity of the distribution function condition](mlrp-and-cdfc-conditions.md), then the first-order approach is valid: every solution of the relaxed problem, in which incentive compatibility is replaced by the agent's first-order condition $\partial_a U(s,a)=0$, solves the original principal–agent problem. Moreover the optimal wage schedule is nondecreasing in the outcome.

These two conditions on the technology are known as the Mirrlees–Rogerson conditions.

## Depends on

- [Principal–agent problem and the first-order approach](principal-agent-first-order-model.md)
- [Monotone likelihood ratio property and convexity of the distribution function condition](mlrp-and-cdfc-conditions.md)

## Proof depends on

- [Karush–Kuhn–Tucker conditions](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/karush-kuhn-tucker-mixed.md)

## Expansion

A proof must show that the multiplier of the first-order condition in the relaxed problem is nonnegative, so that MLRP and the pointwise optimality conditions make the wage schedule nondecreasing in the outcome. It must then rewrite the agent's expected utility by summation by parts as

$$
U(s,a)=u(s_m)-\sum_{j=1}^{m-1}F_j(a)\,\bigl(u(s_{j+1})-u(s_j)\bigr)-a,
$$

conclude from CDFC and the monotonicity of the wages that $U(s,\cdot)$ is concave, and deduce that the agent's first-order condition implies incentive compatibility.

## Sources

- William P. Rogerson, "The First-Order Approach to Principal-Agent Problems", *Econometrica* 53(6):1357–1367, 1985, [doi:10.2307/1913212](https://doi.org/10.2307/1913212), Section 4 (the conditions) and Section 5, Proposition 1 and Corollaries 1 and 3.
- J. A. Mirrlees, "The Theory of Moral Hazard and Unobservable Behaviour: Part I", *The Review of Economic Studies* 66(1):3–21, 1999, [doi:10.1111/1467-937x.00075](https://doi.org/10.1111/1467-937x.00075), Section 4, whose examples show that replacing the agent's maximization by her first-order condition can be invalid.
