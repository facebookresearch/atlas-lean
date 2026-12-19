# Lederer-Hurter location under discriminatory pricing

Lederer and Hurter show that when firms compete in delivered prices, each market point pays the second-lowest delivered cost, and location choice becomes a potential game in total cost: cost-minimizing configurations are location equilibria.

**Setting.** A compact set $X$ of market points carries a finite measure $\mu$ of inelastic demand. Each of $n\ge2$ firms chooses a location $\ell_i$ in a compact set $L$, and its delivered marginal cost to $x$ is $c_i(\ell_i,x)$, continuous in $(\ell_i,x)$. Given locations, firms set delivered prices point by point. A point is served by a firm with the lowest delivered cost, and ties are resolved in favor of the efficient firm.

**Theorem (Lederer and Hurter 1986).** For fixed locations, the price equilibrium in which each point pays the second-lowest delivered cost and is served by a lowest-cost firm exists, and firm $i$'s profit equals

$$
\pi_i(\ell)=\int_X\min_{j\ne i}c_j(\ell_j,x)\,d\mu(x)-\int_X\min_jc_j(\ell_j,x)\,d\mu(x).
$$

Consequently every configuration minimizing total cost $\int_X\min_jc_j(\ell_j,x)\,d\mu(x)$ is a Nash equilibrium of the location game, and a location equilibrium exists.

## Expansion

- At each point, Bertrand competition among firms with constant delivered costs makes the lowest-cost firm win at the second-lowest cost.
- Integrate the margin to get the profit formula; the first integral does not depend on $\ell_i$.
- Hence firm $i$ maximizes profit exactly when it minimizes total cost given the others, so total cost is an exact potential.
- Continuity on compact location sets gives a minimizer of total cost, which is an equilibrium.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Lederer and Hurter (1986), Competition of Firms: Discriminatory Pricing and Location, Econometrica 54](https://doi.org/10.2307/1911311)
