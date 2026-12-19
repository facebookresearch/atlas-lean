# Amador–Bagwell optimal delegation via Lagrangian methods

Lagrangian methods yield sufficient, and under regularity necessary, conditions for interval and threshold delegation to be optimal; in the quadratic case a cap is optimal when a simple distributional monotonicity condition holds, and tariff caps are optimal trade agreements.

**Setting.** The delegation problem of the linked definition with quadratic payoffs, bias $b>0$, and $\Theta=[\underline{\theta},\overline{\theta}]$, where $F$ has a continuously differentiable density $f>0$. A cap is $D=(-\infty,a]$: types with $\theta+b\le a$ choose $\theta+b$ and the others choose $a$.

**Theorem (Amador and Bagwell 2013).** If

$$
\theta\mapsto F(\theta)+b\,f(\theta)\quad\text{is nondecreasing on }\Theta,
$$

then a cap is optimal among all delegation sets. At an optimal cap with $\underline{\theta}<a^*-b<\overline{\theta}$,

$$
\mathbb{E}\big[\theta\mid\theta\ge a^*-b\big]=a^* .
$$

In the general model with payoffs linear in a type index, the analogous monotonicity condition is sufficient for threshold delegation and, under their regularity conditions, also necessary; applied to trade policy, it shows tariff caps are optimal agreements.

## Expansion

- Write the problem as maximization over nondecreasing allocations satisfying the agent's envelope condition.
- Construct a nonnegative Lagrange multiplier for the monotonicity constraint from the distributional condition.
- Show the cap maximizes the Lagrangian pointwise, and derive the first-order condition for the cap level.

## Depends on

- [Delegation problem without transfers](delegation-problem-without-transfers.md)

## Proof depends on

- [Delegation problem without transfers](delegation-problem-without-transfers.md)

## Sources

- [Amador, M. and Bagwell, K. (2013), The Theory of Optimal Delegation With an Application to Tariff Caps, Econometrica 81, 1541–1599](https://doi.org/10.3982/ECTA9288)
- Related precursor using the same approach: [Amador, Werning and Angeletos (2006), Commitment vs. Flexibility, Econometrica 74](https://doi.org/10.1111/j.1468-0262.2006.00666.x)
