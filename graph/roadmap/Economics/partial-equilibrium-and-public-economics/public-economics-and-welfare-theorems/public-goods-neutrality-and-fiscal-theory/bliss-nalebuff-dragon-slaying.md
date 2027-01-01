# Bliss-Nalebuff war of attrition for a public good

When one person must privately pay to provide a good everyone enjoys, people wait hoping someone else pays; in the symmetric equilibrium the waiting time rises with private cost, so the lowest-cost person provides, after a delay.

**Setting.** Players $i=1,\dots,n$, $n\ge2$, have private costs $c_i$ drawn independently from a distribution $F$ on $[\underline c,\bar c]$, $0<\underline c<\bar c<1$, with continuous positive density. Time is continuous and payoffs are discounted at rate $\rho>0$. If the good is first provided at time $t$ by player $j$, every player receives $e^{-\rho t}$ and player $j$ additionally pays $c_je^{-\rho t}$; if it is never provided every payoff is zero. A strategy maps a cost to a planned provision time $T(c)\in[0,\infty]$, executed if no one has provided earlier.

**Theorem (Bliss and Nalebuff 1984).** There is a symmetric Bayesian Nash equilibrium in which the common strategy $T$ is continuous and strictly increasing on $[\underline c,\bar c]$ and finite on $[\underline c,\bar c)$. In this equilibrium the good is provided, with probability one, by the player with the lowest cost, at time

$$
T\Big(\min_{1\le i\le n}c_i\Big).
$$

## Expansion

- Reduce the best-response problem of a type $c$ facing opponents using $T$ to the choice of a type to mimic, with the distribution of the opponents minimum cost.
- Derive the first-order condition balancing the discounted cost of waiting against the hazard that another player provides first, giving an ordinary differential equation for $T$.
- Solve it with the appropriate boundary condition and verify global optimality by a single-crossing argument in $c$.
- Conclude that strict monotonicity makes the lowest-cost player stop first.

## Depends on

None.

## Proof depends on

None.

## Sources

- Bliss and Nalebuff (1984), Dragon-slaying and ballroom dancing: the private supply of a public good, Journal of Public Economics: [doi:10.1016/0047-2727(84)90041-0](https://doi.org/10.1016/0047-2727(84)90041-0)
