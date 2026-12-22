# The coefficients of a power series are its Taylor coefficients

Let $\sum_{k \ge 0} c_k (z - z_0)^k$ be a complex power series centred at $z_0 \in \mathbb{C}$ with positive radius of convergence $R$ (possibly $R = \infty$), and let $f(z) = \sum_{k \ge 0} c_k (z - z_0)^k$ on the disc $\{z \in \mathbb{C} : |z - z_0| < R\}$. Then its complex derivatives $f^{(k)}$ exist for all orders on this disc, and for every $k \ge 0$,

$$
c_k = \frac{f^{(k)}(z_0)}{k!},
$$

where $f^{(0)} = f$.

## Depends on

- [Complex derivative at a point](../../../complex-analysis/cauchy-theory/cauchy-riemann-equations/complex-derivative.md)
- [Complex power series centred at a point](power-series-centred-at-a-point.md)
- [Radius of convergence of a complex power series](radius-of-convergence.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the open disc for a finite radius.

## Proof depends on

- [Termwise differentiation of a complex power series](termwise-differentiation-of-a-power-series.md)

## Sources

- Jiří Lebl, *Guide to Cultivating Complex Analysis*, v1.10, Proposition 2.4.2 and Corollary 2.4.3 (pp. 46–47): repeated termwise differentiation throughout the disc and the coefficient formula at the centre, including the constant term.
- M. Beck, G. Marchesi, D. Pixton and L. Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), Corollary 8.1.5 and preceding paragraph (§8.1, p. 122); Theorem 8.1.2 (not read; unverified).
