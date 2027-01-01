# Uniqueness of the coefficients of a power series

Let $z_0 \in \mathbb{C}$, and let $\sum_{k \ge 0} c_k (z - z_0)^k$ and $\sum_{k \ge 0} d_k (z - z_0)^k$ be two complex power series centred at $z_0$. Suppose that there is a real $r > 0$ such that both series converge at every point of the open disc $\{z \in \mathbb{C} : |z - z_0| < r\}$ and have the same sum there:

$$
\sum_{k \ge 0} c_k (z - z_0)^k = \sum_{k \ge 0} d_k (z - z_0)^k \qquad \text{for all } z \text{ with } |z - z_0| < r .
$$

Then $c_k = d_k$ for every $k \ge 0$.

## Depends on

- [Complex power series centred at a point](power-series-centred-at-a-point.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the open disc for a finite radius.

## Proof depends on

- [The coefficients of a power series are its Taylor coefficients](taylor-coefficients-of-a-power-series.md)
- [Existence of the radius of convergence](existence-of-the-radius-of-convergence.md)

## Sources

- Jiří Lebl, *Guide to Cultivating Complex Analysis*, v1.10, Proposition 2.3.2 (p. 42) for the radius; Corollary 2.4.3 and the paragraph after Exercise 2.4.4 (p. 47) for uniqueness from the derivatives of the common sum in a neighbourhood of the centre.
- M. Beck, G. Marchesi, D. Pixton and L. Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), Corollary 8.1.6 (§8.1, p. 122) (not read; unverified).
