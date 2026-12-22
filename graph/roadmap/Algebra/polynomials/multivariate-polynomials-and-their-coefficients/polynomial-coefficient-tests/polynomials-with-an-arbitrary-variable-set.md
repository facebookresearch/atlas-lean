# Multivariate polynomials over a commutative semiring

Let $R$ be a commutative semiring and $I$ any set of variables. Put $M=\mathbb N^{(I)}$, the additive monoid of finitely supported exponent functions $I\to\mathbb N$. The polynomial semiring $R[X_i\mid i\in I]$ is the monoid algebra of $M$ over $R$: its elements are finite formal sums $\sum_{\alpha\in M} c_\alpha X^\alpha$, with coefficients in $R$.

## Sources

- R. Gardner, [*Rings of Polynomials and Formal Power Series*](https://faculty.etsu.edu/gardnerr/5410/notes/III-5.pdf), revision of 24 April 2024, Theorem III.5.3(i) and the following definition, p. 4, for finite variable sets and ring coefficients.
- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (1.1) and (1.3), pp. 1–2, for arbitrary variable sets over commutative rings with identity; neither source treats the full semiring case.
- Mathlib: [MvPolynomial](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Basic.lean#L79 "MvPolynomial").
