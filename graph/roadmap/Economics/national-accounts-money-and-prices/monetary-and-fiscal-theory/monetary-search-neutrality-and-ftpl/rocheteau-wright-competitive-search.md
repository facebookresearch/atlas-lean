# Rocheteau-Wright monetary competitive search

In an alternating-market monetary economy with free entry of sellers, price posting with directed search attains the efficient allocation at the Friedman rule, while bargaining generally does not, because it cannot get both the quantity traded and seller entry right.

**Setting.** Each period has a decentralized market, where buyers and entering sellers meet through a matching function with constant returns, and a frictionless centralized market with quasilinear utility. Buyers get $u(q)$, sellers bear cost $c(q)$, with $u'>0$, $u''<0$, $c'>0$, $c''\ge0$, $u(0)=c(0)=0$; sellers enter at cost $k>0$; Assume an interior efficient trade quantity $q^*>0$ solving $u'(q^*)=c'(q^*)$, and that the entry cost and matching technology give strictly positive interior efficient entry. Let $\eta\in(0,1)$ be the elasticity of the matching probability of buyers with respect to seller entry at the efficient tightness. The nominal rate is $i\ge0$.

**Theorem (Rocheteau and Wright 2005).**

1. Under competitive search (posted terms of trade, directed search, free entry), the equilibrium allocation converges to the efficient one, with $q=q^*$ and efficient entry, as $i\to0$.
2. Under generalized Nash bargaining with buyer share $\theta\in(0,1)$ and $i\to0$, the quantity condition for efficiency is $\theta=1$, while entry at $q^*$ is efficient only if $\theta$ satisfies the Hosios condition $\theta=1-\eta$; with $\eta\in(0,1)$ both cannot hold, so the bargaining equilibrium is inefficient. (The value $\theta=1$ is only a limit: sellers would then get no surplus and, since $k>0$, would not enter.)

## Expansion

- Quasilinearity makes money holdings degenerate after the centralized market, reducing each regime to static problems in $(q,\text{tightness})$.
- Competitive search: sellers post terms maximizing buyers' surplus subject to entry, which yields the planner's first-order conditions plus the wedge $i$ on money holdings.
- Bargaining: compare the bargaining solution's quantity and entry conditions with the planner's, giving the two incompatible requirements.

## Depends on

- [Optimality of the Friedman rule](friedman-rule-optimality.md)

## Proof depends on

None.

## Sources

- Guillaume Rocheteau and Randall Wright, Money in search equilibrium, in competitive equilibrium, and in competitive search equilibrium, Econometrica 73(1), 175-202, 2005: [doi:10.1111/j.1468-0262.2005.00568.x](https://doi.org/10.1111/j.1468-0262.2005.00568.x)
