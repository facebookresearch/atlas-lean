# Invertibility of a polynomial from its constant and nonconstant coefficients

For a polynomial $f=\sum_\alpha c_\alpha X^\alpha$ in finitely many variables over a commutative ring $R$ with identity, let $c_0$ denote the coefficient of the constant monomial. An inverse of $f$ exists in this polynomial ring exactly when $c_0$ is invertible in $R$ and every coefficient $c_\alpha$ with $\alpha\ne0$ is nilpotent in $R$.

## Remarks

In [MvPolynomial.isUnit_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Nilpotent.lean#L58 "MvPolynomial.isUnit_iff") the variable index set can be infinite; the ring still consists of polynomials of finite support.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), edition of 1 September 2013, Exercise (3.37), p. 15, solution (2′), p. 172; (1.1), p. 1, for units.
