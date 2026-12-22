# Convergence at one point gives absolute convergence on the smaller disc

Let $\sum_{k \ge 0} c_k (z - z_0)^k$ be a complex power series centred at $z_0 \in \mathbb{C}$, and suppose that the series converges at some point $w \in \mathbb{C}$, that is, $\sum_{k \ge 0} c_k (w - z_0)^k$ converges. Then the series converges absolutely at every $z \in \mathbb{C}$ with $|z - z_0| < |w - z_0|$. (If $w = z_0$, there is no such $z$.)

## Depends on

- [Complex power series centred at a point](power-series-centred-at-a-point.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the open disc for a finite radius.

## Proof depends on

- [Tail of a geometric series](../../convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md): the nonnegative real majorant, with ratio less than one.

## Expansion

Attach the facts that the terms of a convergent complex series tend to $0$ and are bounded, and the comparison test for nonnegative series.

## Sources

- Jiří Lebl, *Basic Analysis II*, v6.3, §11.3.2, paragraph after the proof of Proposition 11.3.1 (p. 155): convergence at one point gives absolute convergence strictly closer to the centre.
- David R. Wilkins, *Course 214*, second semester 2008, §2 (pp. 25–26) and Proposition 2.4 (pp. 26–27) for the null-term condition, geometric series and comparison; Theorem 2.9, proof (p. 32), for the bounded terms and geometric majorant.
- Jiří Lebl, *Guide to Cultivating Complex Analysis*, v1.10, Proposition A.3.4 (p. 246): a convergent sequence is bounded.
- M. Beck, G. Marchesi, D. Pixton and L. Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), Proposition 7.4.5 (§7.4, pp. 111–112); Exercise 7.5.6; Corollary 7.2.6 (not read; unverified).
