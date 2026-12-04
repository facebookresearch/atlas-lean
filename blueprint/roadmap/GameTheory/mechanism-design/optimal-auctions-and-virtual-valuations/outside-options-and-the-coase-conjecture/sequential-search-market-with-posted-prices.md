# Sequential search market with posted prices

A mass one of ex ante identical sellers with zero marginal cost and a mass one of buyers trade in periods $t = 1, 2, \dots$ with common discount factor $\delta \in (0, 1)$. A buyer's value $v_i$ for seller $i$'s good is private, constant over time, and drawn i.i.d. across sellers from a distribution $F$ with a continuous density $f$ on $[0, \bar v]$, $\bar v < \infty$. Each period: the buyer stays with his current seller or moves to a new seller drawn at random, and on arriving learns his value there; the seller quotes a price; the buyer buys, ending the game with payoff $v_i - p$ for him and $p$ for the seller, or waits. A buyer who leaves a seller never meets that seller again. Sellers may observe the whole market history or only the history at their own store, and equilibrium means perfect Bayesian equilibrium.

A buyer's *continuation value* $w$ is his expected payoff, valued at the start of a period, from moving to a new seller; leaving a seller in one period is worth $\delta w$ in that period's units. For a buyer at seller $i$ with continuation value $w$, the interaction with seller $i$ is the [durable-good sale to a buyer with an outside option](durable-good-sale-to-a-buyer-with-an-outside-option.md) with the constant outside option $\delta w$ and net value $v_i - \delta w$.

## Depends on

- [Durable-good sale to a buyer with an outside option](durable-good-sale-to-a-buyer-with-an-outside-option.md)

## Proof depends on

None.

## Sources

- Simon Board and Marek Pycia, "Outside Options and the Failure of the Coase Conjecture", American Economic Review 104(2) (2014), 656–671, doi:10.1257/aer.104.2.656 (author-hosted copy of the published article: http://www.econ.ucla.edu/sboard/papers/coase.pdf), Section II, the market and its timing (p. 664).
