# Normalizing a quadratic numerator over a linear denominator

**Lemma.** Let $K$ be a field and $x$ an indeterminate. Let $p$ and $q$ be [polynomials over $K$](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) with no common factor of positive degree, $\deg p=2$, and $q(x)=dx+e$ with $d\ne 0$. Put $r=-e/d$ and write $p(x+r)=Ax^2+Bx+C$, where $A\ne 0$. Then $\sigma=C/A$ is nonzero, and the following identity holds in the [rational function field](../exists-alg-equiv-apply-x-eq-moebius.md) $K(x)$:

$$\frac{d}{A}\frac{p(x+r)}{q(x+r)}-\frac{B}{A}=x+\frac{\sigma}{x}.$$

## Depends on

- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Rational function fields](../exists-alg-equiv-apply-x-eq-moebius.md)

## Proof depends on

- [Bézout’s identity for a greatest common divisor](../../../RingTheory/factorization-domains/euclidean-domains/bezout.md), to ensure that $p(r)$ is nonzero at the root $r$ of $q$.

## Sources

- Sandro Mattarei and Marco Pizzato, [*Generalizations of self-reciprocal polynomials*](https://doi.org/10.1016/j.ffa.2017.08.004), *Finite Fields and Their Applications* **48** (2017), 271–288. [arXiv:1609.07677v2](https://arxiv.org/pdf/1609.07677v2#page=5), §2, final paragraph of the proof of Theorem 2, p. 5, translating the denominator root to zero, scaling, and subtracting the constant term of the rational expression.
