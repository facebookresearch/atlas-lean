# A reduced polynomial vanishing on the whole field grid is zero

Let $F$ be a finite field of order $q$, let $I$ be a finite set, and let $P\in F[X_i\mid i\in I]$. Suppose that all exponents in the support of $P$ are at most $q-1$ in each variable. If $P(a)=0$ for every $a\in F^I$, then $P$ is the zero polynomial.

The conclusion is equality of formal polynomials, not merely equality of the corresponding functions.

## Sources

- Sudhir R. Ghorpade, [*A Note on Nullstellensatz over Finite Fields*](https://arxiv.org/pdf/1806.09489v2), arXiv:1806.09489v2 (2018), §2.2, Lemma 2.1, p. 3, with coefficients in the finite field itself.
- Anurag Bishnoi, Pete L. Clark, Aditya Potukuchi and John R. Schmitt, [*On Zeros of a Polynomial in a Finite Grid*](https://arxiv.org/pdf/1508.06020v1), arXiv:1508.06020v1 (2015), §2.2, Theorem 2.5(ii), p. 6, on the full field grid.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPolynomial.eq_zero_of_eval_eq_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Finite/Polynomial.lean#L220 "MvPolynomial.eq_zero_of_eval_eq_zero").
