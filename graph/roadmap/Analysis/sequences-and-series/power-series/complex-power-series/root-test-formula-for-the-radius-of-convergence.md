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
- [Weierstrass M-test: normal convergence implies uniform convergence](../../convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): the majorant step.

## Expansion

Attach the divergence test for complex series (Beck et al., Corollary 7.2.8, p. 105), used outside the disc in the proof of Corollary 7.4.6.

## Sources

- M. Beck, G. Marchesi, D. Pixton and L. Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), Corollary 7.4.6 (§7.4, pp. 112–113; the case $L = 0$ is left to the reader as Exercise 7.5.31, p. 118), <https://matthbeck.github.io/papers/complex.pdf>.
