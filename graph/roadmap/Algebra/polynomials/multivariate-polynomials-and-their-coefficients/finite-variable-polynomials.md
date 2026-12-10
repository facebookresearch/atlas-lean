# Polynomials in finitely many variables over a commutative ring

Let $R$ be a commutative ring with identity and let $X_1,\ldots,X_r$ be indeterminates. The polynomial ring $R[X_1,\ldots,X_r]$ consists of coefficient families $(c_\alpha)_{\alpha\in\mathbb N^r}$ with finite support, written $\sum_\alpha c_\alpha X_1^{\alpha_1}\cdots X_r^{\alpha_r}$. Families are added coefficient by coefficient. For two families $a,b$, the coefficient of their product at $\gamma$ is

$$
\sum_{\alpha+\beta=\gamma} a_\alpha b_\beta.
$$

## Remarks

The [MvPolynomial](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/Basic.lean#L79 "MvPolynomial") construction uses a commutative semiring and an arbitrary set of variables; its monomials have finitely supported exponent functions.

## Sources

- R. Gardner, [*Rings of Polynomials and Formal Power Series*](https://faculty.etsu.edu/gardnerr/5410/notes/III-5.pdf), revision of 24 April 2024, Theorem III.5.3(i) and the definition following it, p. 4 (coefficient families and their operations); we use the commutative unital case.
- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), edition of 1 September 2013, (1.1) and (1.3), pp. 1–2 (ring and polynomial conventions).
