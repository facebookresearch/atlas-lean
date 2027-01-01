# Modulus comparison after reflecting roots across the real axis

Let $P\in\mathbb C[t]$ be nonzero with all roots in the closed lower
half-plane. Write $P^\#(z)=\overline{P(\bar z)}$, the polynomial obtained
by conjugating the coefficients of $P$. For every $z$ with $\operatorname{Im}z>0$,

$$
|P^\#(z)|\le |P(z)|,
$$

with equality if and only if all the roots of $P$ are real. In particular,
a nonzero constant gives equality, and a single root strictly below the
real axis gives strict inequality throughout the open upper half-plane.

## Depends on

- [Polynomials in one variable over a semiring](../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Stable polynomials](stable-polynomials/is-stable.md), in one variable.
- [Modulus of a complex number](../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md)

## Proof depends on

- [Field theory reading route](../../FieldTheory/extensions-and-closure/field-theory-reading-route.md), section 2, item 4, for algebraic closedness of $\mathbb C$.
- [Polynomials splitting into linear factors](polynomials-splitting-into-linear-factors/README.md), under **Meaning and tests**, for recovery from the multiset of roots and leading coefficient.
- [Squared norm of a complex number](../../Analysis/complex-analysis/several-complex-variables/pseudoconvex-domains/squared-norm-of-a-complex-number.md), for comparing distances to a root and its conjugate.
- [Multiplication in polar form](../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/multiplication-in-polar-form.md), for multiplicativity of the modulus.

## Expansion

State the distance comparison for one root separately, including its equality case.

## Sources

The comparison is derived here from factorization over the complex numbers.
