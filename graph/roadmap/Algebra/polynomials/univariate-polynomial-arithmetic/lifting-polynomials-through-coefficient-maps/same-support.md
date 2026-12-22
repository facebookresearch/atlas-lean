# A lift with the same nonzero coefficient positions

Let $f:R\to S$ be a unital homomorphism of semirings, not necessarily commutative. Assume $p\in S[X]$ has at least one coefficientwise lift to $R[X]$. There is a lift $q\in R[X]$ satisfying both

$$f_*(q)=p\qquad\text{and}\qquad\{i:q_i\ne0\}=\{i:p_i\ne0\},$$

where $f_*$ applies $f$ to the coefficients, and $q_i,p_i$ denote the coefficients of $X^i$. The equal supports belong to this choice of lift. The claim does not require every lift of $p$ to have the same support.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, §1, (1.3), p. 2, for the finite coefficient expansion and its image formula over commutative rings. The choice preserving the whole support, rather than only the degree, is the pinned assertion.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.exists_support_eq_of_mem_lifts](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Lifts.lean#L146 "Polynomial.exists_support_eq_of_mem_lifts").
