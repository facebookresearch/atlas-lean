# Block-shaped limit order book with resilience

A trader buys a fixed number of shares over $[0, T]$ against a sell side of constant depth $q$ above the ask, with a permanent impact $0 \le \lambda \le 1/q$ and a transient impact that decays at the resilience rate $\rho \ge 0$; schedules combine block trades at stopping times with a continuous trading rate, and their cost is the integral of the ask price against the trades.

## Idea

Execution cost depends on how fast liquidity returns after a trade, not only on how much is there. This card fixes the order-book model and the class of admissible schedules of Obizhaeva and Wang, in which large trades consume liquidity and new limit orders refill the book at a rate proportional to the price deviation.

## Statements

- [Block-shaped limit order book with resilience](block-shaped-order-book-model.md)

## Sources

- A. A. Obizhaeva and J. Wang, "Optimal trading strategy and supply/demand dynamics", *Journal of Financial Markets* 16(1):1–32, 2013, <https://doi.org/10.1016/j.finmar.2012.09.001>.
