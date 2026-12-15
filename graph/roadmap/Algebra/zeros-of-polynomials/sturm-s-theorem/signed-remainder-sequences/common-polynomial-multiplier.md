# A common polynomial multiplier scales the entire signed remainder sequence

Let $K$ be a field with decidable equality. Let $p,q,r\in K[X]$ with $r\ne0$. If the two-input signed remainder sequence $S(p,q)$ is the list $(u_0,\ldots,u_{m-1})$, then

$$S(rp,rq)=(ru_0,\ldots,ru_{m-1}).$$

This is an equality of ordered lists, including when the list is empty. The multiplier $r$ need not be constant or a unit, and the entries are not rescaled to become monic.

## Sources

- Wenda Li, Grant Olney Passmore and Lawrence C. Paulson, [*A Complete Decision Procedure for Univariate Polynomial Problems in Isabelle/HOL*](https://arxiv.org/pdf/1506.08238v1), arXiv:1506.08238v1 (26 June 2015), Definition 2, p. 3, for the unnormalized sequence used on both sides.
- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2, §7.2, Theorem 7.10, p. 178, for uniqueness of polynomial division with degree-bounded remainder. The equality of lists for a common polynomial multiplier is the pinned statement.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.sturmSeq_mul_left](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Sturm/Sequence.lean#L139 "Polynomial.sturmSeq_mul_left").
