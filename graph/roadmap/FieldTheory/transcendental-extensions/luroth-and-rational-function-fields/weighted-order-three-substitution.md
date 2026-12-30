# Polynomials invariant under a weighted order-three substitution

Let $K$ be any field, let $n$ be a nonnegative integer, and let $F\in K[x]$ have degree exactly $3n$. For the order-three substitution $x\mapsto 1/(1-x)$, the following two conditions are equivalent:

**Weighted invariance.** Substitution followed by multiplication by $(x-1)^{3n}$ recovers the polynomial:

$$
(x-1)^{3n} F\left(\frac{1}{1-x}\right)=F(x).
$$

**Polynomial representation.** There is a polynomial $f\in K[y]$ of degree exactly $n$ such that

$$
F(x)=x^n(x-1)^n f\left(\frac{x^3-3x+1}{x(x-1)}\right).
$$

The equalities are identities in $K(x)$, not tests at individual values of $x$. The statement includes characteristic three.

## Depends on

- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), over the field $K$, for $F$ and $f$.
- [Rational function fields](../exists-alg-equiv-apply-x-eq-moebius.md), for the fractional linear substitution acting on $K(x)$.

## Proof depends on

- [Fixed subfield of a monoid action](../../galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/fixed-field-of-automorphisms.md)
- [When a Möbius orbit sum generates the fixed field](mobius-orbit-sum.md)
- [Elements of a simple extension as quotients of polynomial values](simple-extension-fractions.md)
- [Polynomial criterion for weighted rational substitution](polynomial-criterion-for-weighted-rational-substitution.md)

## Expansion

- The expression of the displayed cubic quotient as the sum of the three images of $x$.
- The transformation law of $x(x-1)$ under $x\mapsto 1/(1-x)$.

## Related results

- [A single nonconstant orbit coefficient parametrizes the others](https://github.com/facebookresearch/atlas-lean/blob/b9f04877787915b0c0608d071541bd26faf34714/graph/roadmap/FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/coefficients-of-orbit-polynomials-for-m-bius-tra/affine-dependence.md) describes orbit coefficients for a general finite Möbius group. It does not assert the polynomial representation above.

## Sources

- Sandro Mattarei and Marco Pizzato, [*Generalizations of self-reciprocal polynomials*](https://doi.org/10.1016/j.ffa.2017.08.004), *Finite Fields and Their Applications* **48** (2017), 271–288, Lemma 11. In [arXiv:1609.07677v2](https://arxiv.org/pdf/1609.07677v2), the statement, proof and note on characteristic three are on p. 16.
