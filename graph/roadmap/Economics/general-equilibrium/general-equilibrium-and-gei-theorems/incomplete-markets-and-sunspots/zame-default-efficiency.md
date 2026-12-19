# Zame efficiency and the role of default

Allowing default with finite penalties changes realized security payoffs and hence can change the span of attainable transfers. This can improve welfare without completing markets: with $J<S$ pooled assets the realized payoff matrix still has rank at most $J$.

**Setting.** Two-period economies with $S$ states, $L$ goods, households with continuous, strictly increasing, concave utilities and endowments $e^h\gg 0$, and $J<S$ securities that promise bundles of goods. Sellers may default; default in state $s$ costs a utility penalty $\lambda_{s}\ge 0$ per unit of real shortfall, and buyers receive pooled deliveries. Infinite penalties correspond to no default.

**Theorem (Zame 1993).** (i) For every finite penalty vector an equilibrium with default exists. (ii) There exist such economies in which some equilibrium with finite penalties Pareto dominates every equilibrium of the same economy without default, that is

$$
u^h(x^h_{\lambda})-\text{penalty}^h_{\lambda}>u^h(x^h_{\infty})\qquad\text{for all }h .
$$

## Depends on

- [GEI economy with default penalties](default-penalty-gei-economy.md)

## Proof depends on

None.

## Expansion

- Show existence by bounding positions through the penalties and applying a fixed-point theorem to a truncated economy, then removing the truncation.
- Observe that equilibrium delivery rates make the realized payoff of each security a state-dependent fraction of its promise, enlarging the span of realized payoffs.
- Construct an example where this enlarged span supports allocations Pareto superior to every no-default equilibrium, and verify optimality of default choices.

## Sources

- Zame, W. R. (1993). Efficiency and the role of default when security markets are incomplete. American Economic Review 83, 1142-1164.
- [Dubey, P., Geanakoplos, J. and Shubik, M. (2005). Default and Punishment in General Equilibrium. Econometrica 73, 1-37 (related later development of the same framework).](https://doi.org/10.1111/j.1468-0262.2005.00563.x)
