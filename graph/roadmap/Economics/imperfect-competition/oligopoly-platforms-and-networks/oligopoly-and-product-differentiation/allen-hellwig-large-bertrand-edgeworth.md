# Allen-Hellwig Bertrand-Edgeworth in large markets

Allen and Hellwig show that price competition with capacity constraints becomes nearly competitive in large markets: mixed equilibria exist, and as each firm's capacity becomes small relative to the market, prices concentrate at the competitive level with probability approaching one, provided that there is no excess capacity at price zero and the competitive price is unique.

**Setting.** Market demand $D:[0,\infty)\to[0,\infty)$ is continuous and nonincreasing, positive for small prices and zero for large prices. In market $\nu=1,2,\dots$ there are $n_\nu$ firms with zero cost and capacities $k_{i}^{\nu}>0$, total capacity $K_\nu=\sum_ik_i^\nu\to K>0$, and $\max_ik_i^\nu\to 0$. Firms set prices simultaneously; consumers buy first from the cheapest firms up to capacity, and residual demand is rationed proportionally. Assume $D(0)\ge K$ and that $D(p)=K$ at a unique price $p^*$, the competitive price; so $p^*=0$ if $D(0)=K$. (Uniqueness is needed, at $D(0)=K$ too: if $D$ equals $K$ on $[0,1]$ and then falls steeply, all firms charging $1$ can be an equilibrium.)

**Theorem (Allen and Hellwig 1986).** Each market $\nu$ has a mixed-strategy equilibrium. For every sequence of such equilibria and every $\varepsilon>0$, the capacity-weighted probability that a firm charges a price outside $[p^*-\varepsilon,p^*+\varepsilon]$ tends to zero, so the capacity-weighted price distributions converge in distribution to the point mass at $p^*$.

**Excess capacity at price zero.** Existence does not need $D(0)\ge K$, but the convergence does. If $D(0)<K$, the competitive price is $0$, and offers that sell nothing can stand at any price. For $D(p)=\max(1-p,0)$ and $2m$ firms of capacity $1/m$, let $m+1$ firms charge $0$ and $m-1$ firms charge $1$. Any $m$ of the firms at $0$ serve the whole demand, so nobody gains by another price, although nearly half of the capacity is offered at $1$.

## Expansion

- Existence: payoffs are discontinuous only on ties, and the discontinuities satisfy the conditions of the Dasgupta-Maskin existence theorem for mixed equilibria.
- Lower bound: a firm that charges a fixed $p<p^*$ sells its full capacity once $D(p)>K_\nu$, whatever the others charge, so equilibrium payoffs are at least about $p^*k_i^\nu$. (For $p^*=0$ this says nothing.)
- Upper bound: by independence and small capacities the realized distribution of capacity over prices is close to its mean. By the lower bound none of it lies below $p^*-\varepsilon$ in large markets. If a fixed share of capacity were offered above $p^*+\varepsilon$, where $D<K$, then under proportional rationing the cheaper offers would exhaust demand before the dearest ones are reached. The dearest firms would face residual demand that is small with probability near one, so their payoffs would be small relative to their capacity. But a positive price just below the level at which demand is exhausted sells full capacity with probability near one, so these firms would gain by changing to it. Such a price exists because the offers at price $0$ alone cannot exhaust demand: $D(0)\ge K$, and not all capacity is offered at $0$.
- Combine the bounds to show the mass outside $[p^*-\varepsilon,p^*+\varepsilon]$ vanishes as firms become small.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Allen and Hellwig (1986), Bertrand-Edgeworth Oligopoly in Large Markets, Review of Economic Studies 53](https://doi.org/10.2307/2297646)
