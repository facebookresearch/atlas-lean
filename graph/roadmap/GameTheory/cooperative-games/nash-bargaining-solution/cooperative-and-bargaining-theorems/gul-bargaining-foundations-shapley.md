# Gul's bargaining foundations of the Shapley value

Gul showed that when agents meet in random pairs and trade control of their resources, stationary equilibria in which every meeting ends in agreement give expected payoffs converging to the Shapley value as bargaining frictions vanish.

**Setting.** A TU game $(N,v)$, $|N|\ge 2$, is strictly superadditive. Each agent initially controls her own resource; an agent controlling the resources of coalition $S$ earns the flow payoff $(1-\delta)v(S)$ per period, with discount factor $\delta\in(0,1)$. Each period two of the remaining active agents are matched uniformly at random and one of them, chosen with probability $1/2$, offers a price to buy the other's resources; if the offer is accepted the seller leaves with the price and the buyer controls the union of their resources, otherwise both remain. A stationary subgame perfect equilibrium has immediate agreement if every meeting on the equilibrium path ends in a sale.

**Theorem (Gul 1989, immediate-agreement form).** For every $\varepsilon>0$ there is $\bar\delta<1$ such that, for all $\delta\in(\bar\delta,1)$, every stationary subgame perfect equilibrium with immediate agreement gives each player an expected payoff within $\varepsilon$ of her Shapley value $\mathrm{Sh}_i(N,v)$.

**Conventions.** The displayed limit uses immediate agreement, the sufficient condition in the restatement discussed in [Hart and Levy (1999), Efficiency Does Not Imply Immediate Agreement](http://www.ma.huji.ac.il/hart/papers/gul.pdf), remarks 3–4. Their example shows that maximal expected total surplus alone does not force all meetings to end in agreement, even under strict superadditivity; it does not establish that an efficient stationary subgame-perfect equilibrium delays.

## Depends on

None.

## Proof depends on

None.

## Expansion

- In a stationary equilibrium with immediate agreement, a seller is paid her discounted continuation value, so equilibrium values satisfy a recursion over the sets of remaining agents.
- As $\delta\to 1$, this recursion becomes the Hart-Mas-Colell potential recursion, averaging marginal contributions over random merger orders.
- The resulting limit payoffs satisfy the potential identity, so they equal the Shapley value.

## Sources

- Gul, F. (1989). Bargaining foundations of Shapley value. Econometrica 57, 81-95. [doi:10.2307/1912573](https://doi.org/10.2307/1912573)
