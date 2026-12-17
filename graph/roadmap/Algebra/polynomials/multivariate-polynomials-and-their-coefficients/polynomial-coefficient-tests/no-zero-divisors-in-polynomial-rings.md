# Products of nonzero multivariate polynomials over a semiring without zero divisors

Let $R$ be a commutative semiring in which $ab=0$ forces $a=0$ or $b=0$. For any set $I$, if $f,g\in R[X_i\mid i\in I]$ satisfy $fg=0$, then $f=0$ or $g=0$.

## Sources

- R. Gardner, [*Rings of Polynomials and Formal Power Series*](https://faculty.etsu.edu/gardnerr/5410/notes/III-5.pdf), revision of 24 April 2024, Theorem III.5.3(ii), p. 4, for polynomials in finitely many variables over a ring without zero divisors.
- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (2.3), p. 7, for an arbitrary set of variables over an integral domain; the cited texts do not assert the result over arbitrary commutative semirings without zero divisors.
- Mathlib: [MvPolynomial.instNoZeroDivisors](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Basic.lean#L193 "MvPolynomial.instNoZeroDivisors").
