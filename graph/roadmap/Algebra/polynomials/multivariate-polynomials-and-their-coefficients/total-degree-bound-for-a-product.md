# Total degree bound for a product of multivariate polynomials

Let $R$ be a commutative semiring and $I$ any set of variables. For $a,b\in R[X_i\mid i\in I]$,

$$
\operatorname{totalDegree}(ab)\le \operatorname{totalDegree}(a)+\operatorname{totalDegree}(b).
$$

The total degree is the maximum sum of exponents among monomials with nonzero coefficient, with value zero for the zero polynomial.

## Sources

- Pinned Mathlib: [`MvPolynomial.totalDegree_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Degrees.lean#L502-L504), with [`totalDegree`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Degrees.lean#L432-L433) and [`totalDegree_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Degrees.lean#L460-L461).
