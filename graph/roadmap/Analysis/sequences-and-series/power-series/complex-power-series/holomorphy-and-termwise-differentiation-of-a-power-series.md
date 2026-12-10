# Power series are holomorphic and differentiate term by term

Let $\sum_{k \ge 0} c_k (z - z_0)^k$ be a complex power series centred at $z_0 \in \mathbb{C}$ whose radius of convergence $R$ satisfies $R > 0$ (possibly $R = \infty$), let $D = \{z \in \mathbb{C} : |z - z_0| < R\}$ ($D = \mathbb{C}$ when $R = \infty$), and let $f(z) = \sum_{k \ge 0} c_k (z - z_0)^k$ for $z \in D$. Then:

1. $f$ is holomorphic on $D$, that is, complex differentiable at every point of $D$;
2. for every $z \in D$, the series $\sum_{k \ge 1} k\,c_k (z - z_0)^{k-1}$ converges and

    $$
    f'(z) = \sum_{k \ge 1} k\,c_k (z - z_0)^{k-1} ;
    $$

3. the power series $\sum_{k \ge 1} k\,c_k (z - z_0)^{k-1}$ also has radius of convergence $R$.

## Depends on

- [Complex power series centred at a point](power-series-centred-at-a-point.md)
- [Radius of convergence of a complex power series](radius-of-convergence.md)

## Proof depends on

- [Existence of the radius of convergence](existence-of-the-radius-of-convergence.md)
- [Termwise differentiation of locally normally convergent holomorphic series](../../convergence/normal-convergence-of-series-of-functions/has-deriv-at-tsum.md)

## Sources

- M. Beck, G. Marchesi, D. Pixton and L. Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), Theorem 8.1.1 (§8.1, p. 120) and Theorem 8.1.2 (§8.1, p. 121), <https://matthbeck.github.io/papers/complex.pdf>.
