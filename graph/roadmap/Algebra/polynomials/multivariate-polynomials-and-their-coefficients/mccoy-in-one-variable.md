# A scalar annihilator for a polynomial zero divisor in one variable

Let $R$ be a commutative ring with identity. Suppose $f\in R[Y]$ is nonzero and there is a nonzero $g\in R[Y]$ with $fg=0$. Then there is a scalar $c\in R$, different from zero, such that $cf=0$ in $R[Y]$.

## Remarks

The pinned [Polynomial.notMem_nonZeroDivisors_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/AlgebraMap.lean#L757 "Polynomial.notMem_nonZeroDivisors_iff") gives an equivalence for polynomials over a commutative semiring: having a nonzero polynomial annihilator is equivalent to having a nonzero scalar annihilator. Its statement does not assume the given polynomial is nonzero.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), edition of 1 September 2013, Exercise (3.36)(3), p. 15, existence of a scalar annihilator, with the proof on pp. 171–172; the exercise specifies a nonzero leading coefficient.
