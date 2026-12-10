# Convergence at one point gives absolute convergence on the smaller disc

Let $\sum_{k \ge 0} c_k (z - z_0)^k$ be a complex power series centred at $z_0 \in \mathbb{C}$, and suppose that the series converges at some point $w \in \mathbb{C}$, that is, $\sum_{k \ge 0} c_k (w - z_0)^k$ converges. Then the series converges absolutely at every $z \in \mathbb{C}$ with $|z - z_0| < |w - z_0|$. (If $w = z_0$, there is no such $z$.)

## Depends on

- [Complex power series centred at a point](power-series-centred-at-a-point.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the open disc for a finite radius.

## Proof depends on

- [Tail of a geometric series](../../convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md): the nonnegative real majorant, with ratio less than one.

## Expansion

Attach the facts that the terms of a convergent complex series tend to $0$ and are bounded (Beck et al., Exercise 7.5.6) and the comparison test for nonnegative series (Corollary 7.2.6), used in the proof of Proposition 7.4.5 on p. 112.

## Sources

- M. Beck, G. Marchesi, D. Pixton and L. Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), Proposition 7.4.5 (§7.4, pp. 111–112), <https://matthbeck.github.io/papers/complex.pdf>.
