# Nilpotence of a polynomial can be tested on its coefficients

Let $R$ be a commutative ring with identity and $I$ any set. For $f\in R[X_i\mid i\in I]$, write $c_\alpha$ for the coefficient with exponent function $\alpha\in\mathbb N^{(I)}$. Then $f$ is nilpotent if and only if for every $\alpha$ there exists a positive integer $n$ such that $c_\alpha^n=0$.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (3.37), p. 15, and solution (1′), p. 172, for finitely many variables; the arbitrary-index-set statement is not in that exercise.
- Mathlib: [MvPolynomial.isNilpotent_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Nilpotent.lean#L46 "MvPolynomial.isNilpotent_iff").
