# Lederer-Hurter location under discriminatory pricing

Lederer and Hurter show that when firms compete in delivered prices, there is a price equilibrium in which each market point pays the second-lowest delivered cost, and with these prices location choice becomes a potential game in total cost: cost-minimizing configurations are location equilibria.

**Setting.** A compact set $X$ of market points carries a finite measure $\mu$ of inelastic demand. Each of $n\ge2$ firms chooses a location $\ell_i$ in a compact set $L$, and its delivered marginal cost to $x$ is $c_i(\ell_i,x)$, continuous in $(\ell_i,x)$. Given locations, firms set delivered prices point by point. A point buys from a firm with the lowest delivered price, and price ties are resolved in favor of a firm with the lowest delivered cost. In the location game, firms earn their profits in the price equilibrium of the theorem.

**Theorem (Lederer and Hurter 1986).** For fixed locations, the price equilibrium in which each point pays the second-lowest delivered cost and is served by a lowest-cost firm exists, and firm $i$'s profit in it equals

$$
\pi_i(\ell)=\int_X\min_{j\ne i}c_j(\ell_j,x)\,d\mu(x)-\int_X\min_jc_j(\ell_j,x)\,d\mu(x).
$$

Consequently every configuration minimizing total cost $\int_X\min_jc_j(\ell_j,x)\,d\mu(x)$ is a Nash equilibrium of the location game, and a location equilibrium exists. Without further restrictions the price equilibrium is not unique: at a point with delivered costs $1$ and $2$ both firms can also quote $\frac32$.

## Expansion

- At each point, let a lowest-cost firm quote the second-lowest delivered cost and every other firm its own delivered cost. This is a pure price equilibrium: the lowest-cost firm wins by the tie rule and would lose the point at a higher price, and no other firm can win it without a loss.
- Integrate the margin to get the profit formula; the first integral does not depend on $\ell_i$.
- Hence a move by firm $i$ alone changes its profit by minus the change in total cost. So firm $i$ maximizes profit exactly when it minimizes total cost given the others, and minus total cost is an exact potential.
- Continuity on compact location sets gives a minimizer of total cost, which is an equilibrium.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Lederer and Hurter (1986), Competition of Firms: Discriminatory Pricing and Location, Econometrica 54](https://doi.org/10.2307/1911311)
