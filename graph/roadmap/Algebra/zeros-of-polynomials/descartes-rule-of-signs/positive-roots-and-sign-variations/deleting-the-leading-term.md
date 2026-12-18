# How removing the leading term changes sign variation

Let $R$ be a unital semiring equipped with a linear order, let $P\in R[X]$ be nonzero, and form $Q$ by deleting the leading term of $P$. Write $V$ for the number of sign changes after zero coefficients are omitted. Then

$$V(P)=V(Q)+\begin{cases}1&\text{if the leading coefficients of }P\text{ and }Q\text{ have opposite signs},\\0&\text{otherwise}.\end{cases}$$

If $Q$ is zero, its leading coefficient has sign zero, and the second case applies. If $Q$ is nonzero, the comparison uses its actual leading term, even when there is a gap between its exponent and the degree of $P$.

## Sources

- R. D. Arthan, [*Descartes’ Rule of Signs by an Easy Induction*](https://arxiv.org/pdf/0710.1881v2), arXiv:0710.1881v2 (14 October 2007), p. 1, definition by pairs with only zero coefficients between them. This supplies the real-coefficient counting convention; the exact leading-term recurrence over a semiring with a linear order is the pinned statement.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.signVariations_eq_eraseLead_add_ite](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/RuleOfSigns.lean#L75 "Polynomial.signVariations_eq_eraseLead_add_ite").
