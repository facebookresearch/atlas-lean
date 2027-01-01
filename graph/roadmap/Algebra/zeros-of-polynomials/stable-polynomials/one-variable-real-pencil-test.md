# The one-variable Hermite–Kakeya–Obreschkoff test

Let $f,g\in\mathbb R[t]$. Call a univariate polynomial stable if it has no zero with positive imaginary part. Write $i^2=-1$. The following are equivalent:

1. For every pair of real numbers $a,b$, the polynomial $af+bg$ is stable or identically zero.
2. Either $f+ig$ or $g+if$ is stable, or both $f$ and $g$ vanish identically.

## Depends on

- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Stable polynomials](is-stable.md)

## Proof depends on

- [Modulus comparison after reflecting roots across the real axis](../modulus-after-reflecting-polynomial-roots.md), applied to the stable complex combination.
- [Continuous evaluation of a polynomial](../../../Topology/topological-rings-fields/continuity-of-polynomial-evaluation/continuous-evaluation-of-a-polynomial.md), along a segment in the upper half-plane.
- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md), to exclude a sign change of the imaginary part of $f/g$ for independent inputs.
- [Proper position of two real polynomials](../real-rooted-polynomials/generalized-laguerre-multiplier-sequences/proper-position-in-one-variable.md), for the alternative interlacing criterion with its Wronskian sign and zero convention.
- [The Hermite–Biehler test for proper position](../real-rooted-polynomials/generalized-laguerre-multiplier-sequences/hermite-biehler-for-proper-position.md), for the alternative formulation in terms of the two orders.

## Expansion

Separate proportional inputs, including one or two zero polynomials, from independent inputs.
Check the proper-position formulation and the zero convention against the cited theorems.

## Sources

- Julius Borcea and Petter Brändén, [*Multivariate Pólya-Schur classification problems in the Weyl algebra*](https://arxiv.org/pdf/math/0606360v6), arXiv:math/0606360v6 (2009), §1, Theorems 1.4 and 1.5 and the zero convention on p. 4. The [record](https://arxiv.org/abs/math/0606360) names *Proc. Lond. Math. Soc.*
