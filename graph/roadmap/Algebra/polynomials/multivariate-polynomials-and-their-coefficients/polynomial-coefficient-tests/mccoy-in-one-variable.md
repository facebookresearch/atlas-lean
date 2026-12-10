# Polynomial and scalar annihilators in one variable

Let $R$ be a commutative semiring and let $f$ be any polynomial in $R[Y]$. There exists a nonzero polynomial $g\in R[Y]$ with $fg=0$ if and only if there exists a nonzero scalar $c\in R$ with $c f=0$ in $R[Y]$.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (3.36)(3), p. 15, and solution, pp. 171–172. The exercise gives the forward implication for a nonzero polynomial over a commutative ring with identity, not the general semiring equivalence.
- Mathlib: [Polynomial.notMem_nonZeroDivisors_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/AlgebraMap.lean#L757 "Polynomial.notMem_nonZeroDivisors_iff").
