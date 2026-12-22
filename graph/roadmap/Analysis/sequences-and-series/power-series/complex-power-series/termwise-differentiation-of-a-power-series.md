# Termwise differentiation of a complex power series

Let $\sum_{k \ge 0} c_k (z - z_0)^k$ be a complex power series centred at $z_0 \in \mathbb{C}$ whose radius of convergence $R$ satisfies $R > 0$ (possibly $R = \infty$), let $D = \{z \in \mathbb{C} : |z - z_0| < R\}$ ($D = \mathbb{C}$ when $R = \infty$), and let $f(z) = \sum_{k \ge 0} c_k (z - z_0)^k$ for $z \in D$. Then:

1. for every $z \in D$, the series $\sum_{k \ge 1} k\,c_k (z - z_0)^{k-1}$ converges and

    $$
    f'(z) = \sum_{k \ge 1} k\,c_k (z - z_0)^{k-1} ;
    $$

2. the power series $\sum_{k \ge 1} k\,c_k (z - z_0)^{k-1}$ also has radius of convergence $R$.

## Depends on

- [Complex derivative at a point](../../../complex-analysis/cauchy-theory/cauchy-riemann-equations/complex-derivative.md)
- [Complex power series centred at a point](power-series-centred-at-a-point.md)
- [Radius of convergence of a complex power series](radius-of-convergence.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the open disc for a finite radius.

## Proof depends on

- [Holomorphy of the sum of a power series](holomorphy-of-the-sum-of-a-power-series.md)
- [Termwise integration of a power series along a path](termwise-integration-of-a-power-series-along-a-path.md): interchange on an interior circle.
- [Existence of the radius of convergence](existence-of-the-radius-of-convergence.md): for the comparison of radii.

## Expansion

Attach Cauchy's integral formula for the first derivative, applied to the sum and to the monomials.

## Sources

- Jiří Lebl, *Guide to Cultivating Complex Analysis*, v1.10, Proposition 2.4.2 (pp. 46–47) for the termwise derivative on the disc, and Theorem 3.3.4 (pp. 74–75) for its Cauchy formula.
- Dan Romik, *Complex Analysis Lecture Notes*, May 14, 2020, proof of Theorem 4 (p. 12) for equality of the two radii, in the translated variable $z-z_0$ (not read; unverified).
- George Cain, *Complex Analysis* (1999), §§8.4–8.5 (pp. 8.8–8.10) for termwise integration against the first-derivative Cauchy kernel on an interior circle.
- M. Beck, G. Marchesi, D. Pixton and L. Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), Theorem 8.1.2 (§8.1, p. 121); Theorem 5.1.1 (§5.1, p. 81) (not read; unverified).
