# Recognizing constant polynomials by total degree zero

Let $R$ be a commutative semiring with identity, let $I$ be any set and let $f\in R[X_i\mid i\in I]$. Total degree is the largest sum of exponents of a monomial with nonzero coefficient, with total degree zero for the zero polynomial. If $c_0$ is the constant coefficient, then

$$\operatorname{totaldeg}(f)=0\quad\Longleftrightarrow\quad f=C(c_0),$$

where $C$ sends a coefficient to the corresponding constant polynomial.

## Related results

- [Recognizing constant polynomials by the absence of variables](empty-variable-support.md)

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (1.3), p. 2, for polynomials as finite expressions in an arbitrary set of indeterminates over a commutative ring. The convention at zero and the equivalence over a semiring are stated at the Mathlib pin.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPolynomial.totalDegree_eq_zero_iff_eq_C](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Degrees.lean#L583 "MvPolynomial.totalDegree_eq_zero_iff_eq_C").
