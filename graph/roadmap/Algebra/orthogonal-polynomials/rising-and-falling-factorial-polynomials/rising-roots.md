# All roots of a rising factorial over a ring without zero divisors

Let $R$ be a nontrivial unital ring without zero divisors; multiplication need not be commutative. For $n\in\mathbb N$ write $A_n(X)=X(X+1)\cdots(X+n-1)$, with $A_0=1$. For every $r\in R$,

$$A_n(r)=0\quad\Longleftrightarrow\quad r=-(k\cdot1_R)\text{ for some }k\in\mathbb N\text{ with }k<n.$$

This describes the set of roots, not their multiplicities. It does not require the elements indexed by different $k$ to be distinct. When $n=0$ there is no such $k$.

## Sources

- NIST, *Digital Library of Mathematical Functions*, release 1.2.8 (15 September 2026), [§5.2(iii), (5.2.7)](https://dlmf.nist.gov/5.2.E7), for vanishing at a negative integer argument $-k$ when $k<n$ in the scalar convention. The converse and the ring hypotheses are those of the pinned theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [ascPochhammer_eval_eq_zero_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Pochhammer.lean#L436 "ascPochhammer_eval_eq_zero_iff").
