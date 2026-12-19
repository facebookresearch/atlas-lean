# Common divisors divide every signed remainder

Let $K$ be a field with decidable equality. Suppose $d,p,q\in K[X]$ satisfy $d\mid p$ and $d\mid q$. For each polynomial $u$ occurring in the two-input signed remainder sequence $S(p,q)$, one has $d\mid u$ in $K[X]$. The divisor $d$ need not be the monic greatest common divisor, and neither input is required to be nonzero.

## Sources

- Wenda Li, Grant Olney Passmore and Lawrence C. Paulson, [*A Complete Decision Procedure for Univariate Polynomial Problems in Isabelle/HOL*](https://arxiv.org/pdf/1506.08238v1), arXiv:1506.08238v1 (26 June 2015), Definition 2 and the paragraph immediately following it, p. 3, for the division recurrence and its connection with greatest common divisors.
- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2, §7.2, Theorem 7.10, p. 178, for the quotient–remainder identity in each nonterminal step. The pinned theorem concerns all common divisors and all entries.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.dvd_of_mem_sturmSeq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Sturm/Sequence.lean#L127 "Polynomial.dvd_of_mem_sturmSeq").
