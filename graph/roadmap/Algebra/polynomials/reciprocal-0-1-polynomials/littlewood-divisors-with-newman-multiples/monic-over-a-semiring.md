# Monicity over a semiring

Let $R$ be a semiring with identity, not necessarily commutative, and let $P\in R[X]$. Write $d$ for the greatest exponent with nonzero coefficient if $P\ne0$, and set $d=0$ if $P=0$. The polynomial is **monic** when its coefficient of $X^d$ equals $1_R$.

For the zero polynomial this condition reads $0_R=1_R$.

## Sources

- Mathlib: [Polynomial.Monic](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/Defs.lean#L59 "Polynomial.Monic").
- Mathlib: [Polynomial.natDegree](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/Defs.lean#L51 "Polynomial.natDegree") and [Polynomial.leadingCoeff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/Defs.lean#L55 "Polynomial.leadingCoeff") for the index and coefficient conventions.
