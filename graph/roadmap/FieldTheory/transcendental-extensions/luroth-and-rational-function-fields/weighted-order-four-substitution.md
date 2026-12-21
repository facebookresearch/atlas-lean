# Polynomials invariant under a weighted order-four substitution

Let $K$ be a field of characteristic different from two. Fix a nonnegative integer $n$ and a polynomial $F\in K[x]$ of degree exactly $4n$. Set

$$
D(x)=x(x-1)(x-\tfrac12),\qquad N(x)=x^4-3x^2+2x-\tfrac14.
$$

The following two conditions are equivalent:

**Weighted invariance.** The substitution $x\mapsto 1/(2-2x)$ satisfies

$$
\left(-\frac14\right)^n(2-2x)^{4n} F\left(\frac{1}{2-2x}\right)=F(x).
$$

**Polynomial representation.** There exists $f\in K[y]$ of degree exactly $n$ for which

$$
F(x)=D(x)^n f\left(\frac{N(x)}{D(x)}\right).
$$

Both conditions are identities in the rational function field $K(x)$.

## Depends on

- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), for the two polynomial rings over $K$.
- [Rational function fields](../exists-alg-equiv-apply-x-eq-moebius.md), for the invertible fractional linear substitution on $K(x)$.
- [Field theory reading route](../../extensions-and-closure/field-theory-reading-route.md), under **Prerequisites**, for the characteristic assumption that makes $2$ and $4$ invertible.

## Proof depends on

- [Fixed subfield of a monoid action](../../galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/fixed-field-of-automorphisms.md), for invariance of a rational function under the four iterates.
- [The extension degree given by a reduced rational function](extension-degree.md), for the degree of $K(x)$ over $K(N/D)$.
- [Artin's degree formula for a fixed field](../../galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/artin-fixed-field-degree.md) and [Tower law for degrees of field extensions](../../../LinearAlgebra/bases-and-dimension/tower-law.md), for identifying the fixed field of the cyclic action.
- [Every field has an algebraic closure](../../extensions-and-closure/algebraic-closures/algebraic-closure-existence.md), for the finite-pole argument that makes the representing function a polynomial.

## Expansion

Adapt the fixed-field and pole arguments of Lemma 11 to the four iterates. The inputs specific to this substitution are the orbit sum $N/D$ and the transformation of $D^n$ giving the displayed scalar and weight.

## Related results

- [Polynomials invariant under a weighted order-three substitution](https://github.com/facebookresearch/atlas-lean/blob/70fdca9e61ebf28f7ea3761844c885e100b65a60/graph/roadmap/FieldTheory/transcendental-extensions/luroth-and-rational-function-fields/weighted-order-three-substitution.md) gives Lemma 11, whose proof supplies the argument used here, with a different substitution and weight.

## Sources

- Sandro Mattarei and Marco Pizzato, [*Generalizations of self-reciprocal polynomials*](https://doi.org/10.1016/j.ffa.2017.08.004), *Finite Fields and Their Applications* **48** (2017), 271–288, Lemma 12. In [arXiv:1609.07677v2](https://arxiv.org/pdf/1609.07677v2), the statement is on p. 16. On v2 p. 17 the authors refer to the argument of Lemma 11 rather than repeat the proof, and identify $N/D$ as the sum of the four iterates.
