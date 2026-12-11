# The binary Q-transform

Let $f\in\mathbb F_2[X]$ have degree $n\ge1$. Its **Q-transform** is

$$f^Q(X)=X^n f(X+X^{-1}).$$

The substitution takes place in Laurent polynomials; multiplying by $X^n$ clears the negative powers. The result has degree $2n$ and is self-reciprocal: reversing its coefficients through degree $2n$ leaves it unchanged. This is different from the ordinary reciprocal $h^*(X)=X^{\deg h}h(X^{-1})$ of a nonzero polynomial.

## Depends on

- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [The Galois field with pⁿ elements](../../finite-field-existence.md)

## Proof depends on

None; this is a definition.

## Expansion

Represent the two substitutions separately. The outer power clears all negative exponents, the leading monomial produces the term of degree twice the input degree, and the substituted argument is unchanged under inversion.

## Related results

- [Reversing the coefficients of a polynomial](https://github.com/facebookresearch/atlas-lean/blob/c7fa5a11d4c34625bbbbfd0a03c5458f5d6c2782/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/reversal-and-reciprocal-polynomials/coefficient-reversal.md), for ordinary coefficient reversal.

## Sources

- S. Ugolini, [*Sequences of binary irreducible polynomials*](https://arxiv.org/pdf/1204.6692v2), arXiv:1204.6692v2 (1 September 2012), §1, p. 1, definitions of the transform and the reciprocal. Published in *Discrete Mathematics* 313 (2013), 2656–2662.
