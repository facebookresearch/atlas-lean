# Invertibility of a polynomial from its constant and nonconstant coefficients

Let $R$ be a commutative ring with identity and $I$ any set. Write $c_\alpha$ for the coefficients of a polynomial $f\in R[X_i\mid i\in I]$, with $c_0$ its constant coefficient. Then $f$ is a unit if and only if $c_0$ is a unit in $R$ and $c_\alpha$ is nilpotent in $R$ for every nonzero exponent function $\alpha\in\mathbb N^{(I)}$.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (3.37), p. 15, and solution (2′), p. 172, for a finite list of variables; this locator does not cover all variable sets.
- Mathlib: [MvPolynomial.isUnit_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Nilpotent.lean#L58 "MvPolynomial.isUnit_iff").
