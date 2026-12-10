# The coefficients of a power series are its Taylor coefficients

Let $\sum_{k \ge 0} c_k (z - z_0)^k$ be a complex power series centred at $z_0 \in \mathbb{C}$ with positive radius of convergence $R$ (possibly $R = \infty$), and let $f(z) = \sum_{k \ge 0} c_k (z - z_0)^k$ on the disc $\{z \in \mathbb{C} : |z - z_0| < R\}$; applying termwise differentiation repeatedly, $f$ has complex derivatives $f^{(k)}$ of every order on this disc. Then for every $k \ge 0$,

$$
c_k = \frac{f^{(k)}(z_0)}{k!},
$$

where $f^{(0)} = f$.

## Depends on

- [Complex power series centred at a point](power-series-centred-at-a-point.md)
- [Radius of convergence of a complex power series](radius-of-convergence.md)
- [Power series are holomorphic and differentiate term by term](holomorphy-and-termwise-differentiation-of-a-power-series.md)

## Proof depends on

- [Power series are holomorphic and differentiate term by term](holomorphy-and-termwise-differentiation-of-a-power-series.md)

## Sources

- M. Beck, G. Marchesi, D. Pixton and L. Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), Corollary 8.1.5 (§8.1, p. 122; derivatives of every order by repeated use of Theorem 8.1.2, as noted just before the corollary), <https://matthbeck.github.io/papers/complex.pdf>.
