# Allen-Hellwig Bertrand-Edgeworth in large markets

Allen and Hellwig show that price competition with capacity constraints becomes nearly competitive in large markets: mixed equilibria exist, and as each firm's capacity becomes small relative to the market, prices concentrate at the competitive level with probability approaching one.

**Setting.** Market demand $D:[0,\infty)\to[0,\infty)$ is continuous and nonincreasing, positive for small prices and zero for large prices. If $D(0)>K$, assume that $D$ crosses $K$ at a unique price. In market $\nu=1,2,\dots$ there are $n_\nu$ firms with zero cost and capacities $k_{i}^{\nu}>0$, total capacity $K_\nu=\sum_ik_i^\nu\to K>0$, and $\max_ik_i^\nu\to 0$. Firms set prices simultaneously; consumers buy first from the cheapest firms up to capacity, and residual demand is rationed proportionally. Let $p^*$ be the competitive price: $p^*=0$ if $D(0)\le K$, and otherwise the price with $D(p^*)=K$.

**Theorem (Allen and Hellwig 1986).** Each market $\nu$ has a mixed-strategy equilibrium. For every sequence of such equilibria and every $\varepsilon>0$, the capacity-weighted probability that a firm charges a price outside $[p^*-\varepsilon,p^*+\varepsilon]$ tends to zero, so the capacity-weighted price distributions converge in distribution to the point mass at $p^*$.

## Expansion

- Existence: payoffs are discontinuous only on ties, and the discontinuities satisfy the conditions of the Dasgupta-Maskin existence theorem for mixed equilibria.
- Lower bound: a small firm can always sell its full capacity at prices slightly below $p^*$ when others price near $p^*$, so equilibrium payoffs are at least about $p^*k_i^\nu$.
- Upper bound: placing substantial probability on prices above $p^*+\varepsilon$ leaves a firm with residual demand that is small under proportional rationing, and the resulting payoff falls short of the lower bound.
- Combine the bounds to show the mass outside $[p^*-\varepsilon,p^*+\varepsilon]$ vanishes as firms become small.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Allen and Hellwig (1986), Bertrand-Edgeworth Oligopoly in Large Markets, Review of Economic Studies 53](https://doi.org/10.2307/2297646)
