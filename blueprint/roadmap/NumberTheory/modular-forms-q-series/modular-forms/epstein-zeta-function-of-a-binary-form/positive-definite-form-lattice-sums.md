# Lattice sums of a positive definite binary form, by the second coordinate

Let
`q(x, y) = a x² + b x y + c y²` with integer coefficients, `a > 0` and `b² - 4ac < 0`, and let
`Re s > 1`. Writing `F(m, n) = q(m, n)^{-s}` (so `F(0, 0) = 0`), the series `∑ F` over `ℤ × ℤ`
converges absolutely, and

$$\frac12 \sum_{(m,n) \ne (0,0)} q(m,n)^{-s}
  = a^{-s}\zeta(2s) + \sum_{m \in \mathbb{Z},\ n \ge 1} q(m,n)^{-s},$$



$$\sum_{(m,n) \ne (0,0)} q(m,n)^{-s} = \zeta(2s) \sum_{\gcd(m,n) = 1} q(m,n)^{-s},$$



$$\frac12 \sum_{\gcd(m,n) = 1} q(m,n)^{-s}
  = a^{-s} + \sum_{m \in \mathbb{Z},\ n \ge 1,\ \gcd(m,n) = 1} q(m,n)^{-s},$$

with `gcd(m, n) = 1` written `IsCoprime m n` and the restricted sums as sums of indicators over
`ℤ × ℤ`.

The second and third identities are main's level-one Epstein/Ogg identities
`MetaMathlibExt.LSeries_one_mul_tsum_coprimePairs` and
`MetaMathlibExt.two_mul_eisensteinSeriesGamma0` (with `MetaMathlibExt.eisensteinSeriesGamma0_eq`),
transported along `q(m, n) = a |n τ - m|²`, where
`τ` is the root of `a τ² + b τ + c = 0` in the upper half-plane, which turns `q(m, n)^{-s}` into
`(a Im τ)^{-s}` times `MetaMathlibExt.oggTerm τ s (n, -m)`; summability is
`MetaMathlibExt.summable_oggTerm`. The first identity regroups the pairs `±(m, n)` and `(m, 0)`.

## Sources

- J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323, (1.3.1) and (1.3.2) (§1.3, p. 312), stated there for the reduced forms of discriminant `-d` without proof.
