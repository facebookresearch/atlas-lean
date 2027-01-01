# Real stability of a polynomial affine in one variable

Let $n\ge 1$ and let $h,g\in\mathbb R[z_1,\ldots,z_{n-1}]$ be polynomials, not both zero. Write $\partial_j$ for formal differentiation in $z_j$. A real polynomial is real stable if it has no zero with every coordinate in the open upper half-plane.

Then $h+z_n g$ is real stable if and only if both conditions hold:

1. For every $a,b\in\mathbb R$, the polynomial $ah+bg$ is either identically zero or real stable.
2. For every $x\in\mathbb R^{n-1}$ and every $1\le j<n$,

    $$
    g(x)\,\partial_j h(x)-h(x)\,\partial_j g(x)\ge 0.
    $$

For $n=1$, the two polynomials are constants and there are no derivative inequalities.

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Real stable polynomials](../is-real-stable.md)
- Formal partial differentiation of multivariate polynomials.

## Proof depends on

- [The one-variable Hermite–Kakeya–Obreschkoff test](../one-variable-real-pencil-test.md)
- [Testing stability on lines of strictly positive direction](../stability-on-positive-direction-lines.md)
- [Real polynomial pencils and complex stability](../real-pencils-and-complex-stability.md)

## Expansion

The Wronskian sign criterion for proper position of two real univariate polynomials, including the case of an identically zero Wronskian.

## Sources

- Petter Brändén, [*Polynomials with the half-plane property and matroid theory*](https://doi.org/10.1016/j.aim.2007.05.011), *Advances in Mathematics* 216 (2007). Locators refer to [arXiv:math/0605678v4](https://arxiv.org/abs/math/0605678v4), the version read: §5, Corollary 5.5, p. 9.
