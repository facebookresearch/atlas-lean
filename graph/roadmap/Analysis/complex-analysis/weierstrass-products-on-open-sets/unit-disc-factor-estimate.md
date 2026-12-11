# Disc estimate for the deviations of elementary factors from one

For every integer $m\ge0$ and every $w$ with $|w|\le1$,

$$|1-E_m(w)|\le |w|^{m+1}.$$

The factor $z\mapsto E_m(z/a)$, for $a\ne0$, has a simple zero at $a$; increasing the index does not increase that zero’s order.

## Depends on

- [Elementary factors for products with prescribed zeros](elementary-factor.md)
- [Open unit disc](../geometric-function-theory/riemann-mapping-theorem/unit-disk.md)
- [Multiplicity of a root of $f = w$](../entire-functions/tur-n-s-three-value-problem/root-mult.md)

## Proof depends on

- [The complex exponential is holomorphic and equal to its own derivative](../../special-functions/elementary-transcendental-functions/real-and-complex-exponential-functions/complex-exponential-derivative.md): differentiating the exponential polynomial gives the derivative of $1-E_m$ as $w^m$ times that exponential.
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md): on a neighborhood of the closed unit disc the Taylor expansion may be used inside a larger disc centered at zero.

## Expansion

Attach the nonnegative Taylor coefficients of $(1-E_m(w))/w^{m+1}$ after removal at zero and their maximum bound by the value at one (Lemmas 8.2.2–3, p. 200).

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §8.2.1, Definition 8.2.1 and the observation after it, Lemmas 8.2.2–3, p. 200.
