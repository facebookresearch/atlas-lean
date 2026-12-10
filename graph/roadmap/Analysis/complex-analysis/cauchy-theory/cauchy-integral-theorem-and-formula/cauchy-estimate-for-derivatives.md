# Cauchy's estimate for derivatives

Let $w \in \mathbb{C}$, $R > 0$ and $M \in \mathbb{R}$, and let $f$ be holomorphic (complex-differentiable at every point) on the open disc $D[w, R] = \{z \in \mathbb{C} : |z - w| < R\}$ with $|f(z)| \le M$ for all $z \in D[w, R]$. Then for every integer $k \ge 0$ the $k$-th complex derivative of $f$ at the centre satisfies

$$
\bigl|f^{(k)}(w)\bigr| \le \frac{k!\,M}{R^k},
$$

where $f^{(0)} = f$.

## Depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Holomorphic functions are infinitely differentiable](holomorphic-is-infinitely-differentiable.md)

## Proof depends on

- [Analytic On Nhd iff differentiable On of finite Dimensional](../../several-complex-variables/holomorphic-functions-of-several-variables-are-a/analytic-on-nhd-iff-differentiable-on-of.md)
- [Taylor's theorem with Cauchy integral remainder](../contour-integrals-and-antiderivatives/exists-taylor-remainder-circle-integral.md)
- [ML estimate for contour integrals](../contour-integrals-and-antiderivatives/norm-contour-integral-le.md)

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), open textbook, <https://matthbeck.github.io/papers/complex.pdf>: Corollary 8.1.13, §8.1, p. 124.

## Related topics

- [Cauchy's estimate for the coefficients of the Cauchy power series](../contour-integrals-and-antiderivatives/norm-cauchy-power-series-le.md)
- [Cauchy estimates on a ball](../../several-complex-variables/holomorphic-functions-of-several-variables-are-a/norm-iterated-fderiv-le-of-forall-mem-cl.md)
