# Alvarez-Jermann not-too-tight solvency constraints

Constrained-efficient allocations of a limited-commitment economy can be decentralized by complete markets with agent-specific solvency limits set so tight that an agent at its limit is exactly indifferent between repaying and autarky, and such equilibria are constrained efficient.

**Setting.** Take the [Limited-commitment risk-sharing economy](limited-commitment-risk-sharing-economy.md). Agents trade one-period Arrow securities at prices $q(s^t,s_{t+1})>0$ with holdings $a_i(s^{t+1})\ge A_i(s^{t+1})$. Let $J_i(a,s^t)$ be agent $i$'s optimal continuation value with wealth $a$ at $s^t$. Solvency limits are not too tight if

$$
J_i\big(A_i(s^{t+1}),s^{t+1}\big)=V_i^{A}(s_{t+1})\quad\text{for all }i,\ s^{t+1}.
$$

Interest rates are high if the present value of aggregate endowment at the equilibrium prices is finite.

**Theorem (Alvarez and Jermann 2000).**

1. Every competitive equilibrium with not-too-tight solvency limits and high interest rates has a constrained-efficient allocation.
2. Every constrained-efficient allocation whose supporting prices give high interest rates is a competitive equilibrium allocation with not-too-tight solvency limits, after suitable initial transfers.

## Expansion

- Not-too-tight limits make each solvency constraint equivalent to the participation constraint, so equilibrium allocations satisfy participation.
- Part 1: at equilibrium prices a constrained Pareto improvement would have to cost at least as much as the equilibrium allocation for every agent and strictly more for at least one; finite aggregate value allows summing budget inequalities.
- Part 2: price Arrow securities by the highest marginal rate of substitution across agents and set limits at the wealth that makes each agent indifferent to autarky.

## Depends on

- [Limited-commitment risk-sharing economy](limited-commitment-risk-sharing-economy.md)

## Proof depends on

- [Limited-commitment risk-sharing economy](limited-commitment-risk-sharing-economy.md)

## Sources

- [Alvarez and Jermann (2000), Efficiency, Equilibrium, and Asset Pricing with Risk of Default, Econometrica 68(4), 775-797](https://doi.org/10.1111/1468-0262.00137)
