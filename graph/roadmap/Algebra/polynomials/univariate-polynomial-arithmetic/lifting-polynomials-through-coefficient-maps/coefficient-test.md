# A polynomial lifts exactly when all its coefficients lift

Let $f:R\to S$ be a unital homomorphism of semirings, not necessarily commutative. For $p=\sum_{i\geq0}b_i X^i$ in $S[X]$, the following conditions are equivalent:

- There is a polynomial $q\in R[X]$ whose coefficientwise image under $f$ is $p$.
- For every $i\in\mathbb N$ there is an $a\in R$ with $f(a)=b_i$.

The preimage in the second condition can depend on $i$. Coefficients outside the support of $p$ are zero.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, §1, (1.3), p. 2, for the coefficient formula underlying the test in the commutative-ring case. The pinned equivalence also allows noncommutative semirings.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.lifts_iff_coeff_lifts](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Lifts.lean#L72 "Polynomial.lifts_iff_coeff_lifts").
