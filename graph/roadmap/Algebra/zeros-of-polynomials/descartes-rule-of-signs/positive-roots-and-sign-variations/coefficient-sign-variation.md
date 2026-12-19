# Sign variations of a polynomial with zero coefficients omitted

Let $R$ be a unital semiring with a linear order on its elements, and let $P\in R[X]$. List the coefficients of $P$ in descending order of exponent and discard the zero coefficients. The **sign variation** $V(P)$ is the number of adjacent pairs in the remaining list whose signs are opposite, where signs are determined by comparison with $0$ in $R$.

A list with fewer than two entries gives $V(P)=0$. In particular, the coefficient list for the zero polynomial is empty.

## Sources

- R. D. Arthan, [*Descartes’ Rule of Signs by an Easy Induction*](https://arxiv.org/pdf/0710.1881v2), arXiv:0710.1881v2 (14 October 2007), p. 1, opening definition of variation for a list and for a real polynomial. Arthan reads coefficients in ascending order; reversing the list counts the same changes. The pinned definition needs a linear order on the coefficient semiring, without an order-compatibility hypothesis.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.signVariations](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/RuleOfSigns.lean#L49 "Polynomial.signVariations").
