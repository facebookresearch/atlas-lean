# A unit polynomial value stays a unit under a nilpotent change of input

Let $R$ be a commutative ring with identity, $S$ a commutative $R$-algebra with identity, and $P\in R[T]$. Suppose $a,b\in S$ and some positive power of $a-b$ is zero. If the value $P(b)$ is invertible in $S$, then $P(a)$ is invertible in $S$ as well. Both evaluations use the same structure map on coefficients.

The unit hypothesis concerns a value in the target ring. It does not ask that $P$ be invertible in $R[T]$, that $S$ be local, or that $a-b$ have square zero.

## Related results

- [A nilpotent difference of inputs gives a nilpotent difference of polynomial values](nilpotent-difference.md)
- [The units over a reduced ring are exactly its constant units](https://github.com/facebookresearch/atlas-lean/blob/ff543a49119bec722a59f724b0f4d049cfb95c51/graph/roadmap/Algebra/polynomials/multivariate-polynomials-and-their-coefficients/units-and-nilpotents-in-multivariate-polynomials/constant-units.md), for units of a polynomial ring over a reduced base rather than units among the values of a polynomial.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.isUnit_aeval_of_isUnit_aeval_of_isNilpotent_sub](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Nilpotent.lean#L208 "Polynomial.isUnit_aeval_of_isUnit_aeval_of_isNilpotent_sub").
