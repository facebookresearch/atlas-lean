# The signed remainder sequence of two polynomials

Let $K$ be a field with decidable equality. For $p,q\in K[X]$, define the list $S(p,q)$ as follows:

- If $p=0$, the list is empty, regardless of $q$.
- If $p\ne0$ and $q=0$, the list consists only of $p$.
- If $p$ and $q$ are both nonzero, start with $p$ and continue with $S(q,-\operatorname{rem}(p,q))$, where $\operatorname{rem}(p,q)$ is the remainder on dividing $p$ by $q$.

There is no degree-order hypothesis on the starting pair. The second input is a polynomial in its own right, not necessarily the derivative of the first.

## Sources

- Wenda Li, Grant Olney Passmore and Lawrence C. Paulson, [*A Complete Decision Procedure for Univariate Polynomial Problems in Isabelle/HOL*](https://arxiv.org/pdf/1506.08238v1), arXiv:1506.08238v1 (26 June 2015), Definition 2, p. 3, for the signed Euclidean recurrence over a field, displayed there for real polynomials. The two initial-zero conventions above are those of the pinned definition.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.sturmSeq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Sturm/Sequence.lean#L65 "Polynomial.sturmSeq").
