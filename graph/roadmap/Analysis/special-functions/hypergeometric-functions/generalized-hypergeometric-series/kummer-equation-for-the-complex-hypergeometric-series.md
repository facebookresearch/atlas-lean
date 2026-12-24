# Kummer equation for the complex hypergeometric series

For $a,b\in\mathbb C$ with $b\notin\{0,-1,-2,\ldots\}$, let $M(a,b,z)={}_1F_1(a;b;z)$ be the generalized hypergeometric function with the indicated single upper and lower parameters. Its series

$$
\sum_{n=0}^\infty\frac{(a)_n}{(b)_n n!}z^n
$$

converges for every $z\in\mathbb C$. Here $(c)_n$ is the rising factorial, with $(c)_0=1$. The function $w(z)=M(a,b,z)$ is entire and satisfies

$$
z w''(z)+(b-z)w'(z)-a w(z)=0,\qquad w(0)=1.
$$

## Depends on

- [Generalized hypergeometric function](generalized-hypergeometric-value.md)
- [Generalized hypergeometric coefficient](generalized-hypergeometric-coefficient.md)
- [Summability of the generalized hypergeometric series](summable-hypergeometric.md)
- [Admissible lower parameters](lower-parameters-admissible.md)
- [Holomorphic function](../../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

- [Coefficient of a regularized confluent hypergeometric series](../regularized-hypergeometric-series/regularized-hgfun-coeff-singleton-eq.md)
- [Global sum of a regularized confluent hypergeometric series](../regularized-hypergeometric-series/has-sum-regularized-hgfun-singleton.md)
- [Recurrence of the gamma function](../../gamma-function/gamma-function-recurrence.md)
- [The complex gamma function has no zeros away from its poles](../../gamma-function/gamma-function-no-zeros.md)

## Related topics

- [Kummer's confluent hypergeometric function](confluent-hypergeometric.md)

## Expansion

Convert the regularized coefficients to ordinary ones using the gamma recurrence, with admissibility excluding the poles. Justify twice differentiating the series on every disk. Compare successive coefficients in the differential equation, including its constant term.

## Sources

- F. W. J. Olver et al. (eds.), *NIST Digital Library of Mathematical Functions*, version 1.2.9 (15 December 2026), [§13.2(i), (13.2.1)–(13.2.2)](https://dlmf.nist.gov/13.2#E1) and the paragraph following (13.2.4), for the equation, series, value at zero, convergence and holomorphy.
