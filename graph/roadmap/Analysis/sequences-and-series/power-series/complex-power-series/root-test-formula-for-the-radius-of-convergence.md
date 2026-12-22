# Root-test formula for the radius of convergence

Let $\sum_{k \ge 0} c_k (z - z_0)^k$ be a complex power series centred at $z_0 \in \mathbb{C}$, and suppose that the sequence $\big(\sqrt[k]{|c_k|}\big)_{k \ge 1}$ converges to a real number $L$ (so $L \ge 0$). Then the radius of convergence $R$ of the series is

$$
R = \begin{cases} \infty & \text{if } L = 0, \\ 1/L & \text{if } L > 0. \end{cases}
$$

## Depends on

- [Complex power series centred at a point](power-series-centred-at-a-point.md)
- [Radius of convergence of a complex power series](radius-of-convergence.md)

## Proof depends on

- [Existence of the radius of convergence](existence-of-the-radius-of-convergence.md)
- [Tail of a geometric series](../../convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md): summability of the majorizing tail.
- [Weierstrass M-test: normal convergence implies uniform convergence](../../convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): the majorant step.

## Expansion

Attach the divergence test for complex series outside the disc.

## Sources

- Jiří Lebl, *Guide to Cultivating Complex Analysis*, v1.10, (2.4) and Proposition 2.3.2 (p. 42): the reciprocal limsup formula includes $1/0=\infty$. When the roots converge, their limsup is their limit.
- George Cain, *Complex Analysis* (1999), §8.3 (pp. 8.6–8.8), including Exercise 9: the geometric majorant and M-test inside the disc, terms not tending to zero outside it, and the limsup of a convergent sequence.
- M. Beck, G. Marchesi, D. Pixton and L. Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), Corollary 7.4.6 (§7.4, pp. 112–113); Exercise 7.5.31 (p. 118); Corollary 7.2.8 (p. 105) (not read; unverified).
