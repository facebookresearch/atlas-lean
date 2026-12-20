# Recognizing constant polynomials by the absence of variables

Let $R$ be a commutative semiring with identity and $I$ any variable set. For $f\in R[X_i\mid i\in I]$, let $V(f)$ consist of the indices that occur with positive exponent in some monomial with nonzero coefficient. Write $c_0$ for the constant coefficient and $C:R\to R[X_i\mid i\in I]$ for the constant-polynomial map. Then

$$V(f)=\varnothing\quad\Longleftrightarrow\quad f=C(c_0).$$

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (1.3), p. 2, for polynomials as finite expressions in an arbitrary set of indeterminates over a commutative ring. The exact variable-set criterion, including semiring coefficients, is the pinned theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPolynomial.vars_eq_empty_iff_eq_C](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Variables.lean#L158 "MvPolynomial.vars_eq_empty_iff_eq_C").
