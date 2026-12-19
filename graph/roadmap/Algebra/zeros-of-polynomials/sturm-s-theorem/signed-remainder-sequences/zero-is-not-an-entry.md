# A signed remainder sequence contains no zero polynomial

Let $K$ be a field with decidable equality. For arbitrary $p,q\in K[X]$, the zero polynomial is not an entry of the two-input signed remainder sequence $S(p,q)$. This includes $p=0$: in that case the assertion is about an empty list. A zero remainder signals termination and is not appended.

## Sources

- Wenda Li, Grant Olney Passmore and Lawrence C. Paulson, [*A Complete Decision Procedure for Univariate Polynomial Problems in Isabelle/HOL*](https://arxiv.org/pdf/1506.08238v1), arXiv:1506.08238v1 (26 June 2015), Definition 2, p. 3, where the displayed sequence stops before its first zero remainder. The pinned assertion also allows a zero first or second input.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.zero_notMem_sturmSeq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Sturm/Sequence.lean#L109 "Polynomial.zero_notMem_sturmSeq").
