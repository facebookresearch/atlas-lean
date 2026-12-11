# The mirror of a trinomial keeps its outer exponents

Let $R$ be a unital semiring, not necessarily commutative. Fix $0\leq k<m<n$ and $u,v,w\in R$ with $u\neq0$ and $w\neq0$. For $f=uX^k+vX^m+wX^n$, its mirror is

$$f^\star=wX^k+vX^{n-m+k}+uX^n.$$

The mirror reflects within the occupied range of exponents rather than starting at exponent zero. The formula does not require the middle coefficient $v$ to be nonzero.

## Related results

- [Reversing the coefficients of a polynomial](https://github.com/facebookresearch/atlas-lean/blob/c7fa5a11d4c34625bbbbfd0a03c5458f5d6c2782/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/reversal-and-reciprocal-polynomials/coefficient-reversal.md)

## Sources

- Keith Conrad, [*Irreducibility of $x^n-x-1$*](https://kconrad.math.uconn.edu/blurbs/ringtheory/irredselmerpoly.pdf), PDF dated 10 August 2026, §2, p. 1, for ordinary reversal, which agrees with the mirror at nonzero constant coefficient. The shifted formula over a semiring is the pinned statement.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.trinomial_mirror](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/UnitTrinomial.lean#L105 "Polynomial.trinomial_mirror").
