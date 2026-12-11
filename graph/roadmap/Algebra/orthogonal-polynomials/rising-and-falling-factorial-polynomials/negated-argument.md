# Negating the argument exchanges the two factorials with a sign

Let $R$ be a unital ring, not necessarily commutative. For $k\ge0$ put $A_k(X)=X(X+1)\cdots(X+k-1)$ and $F_k(X)=X(X-1)\cdots(X-k+1)$ in $R[X]$. Both empty products equal $1$. For every $r\in R$ and every $n\in\mathbb N$,

$$A_n(-r)=(-1)^n F_n(r).$$

The sign multiplies the falling value; at $n=0$ both sides are $1$.

## Sources

- NIST, *Digital Library of Mathematical Functions*, release 1.2.8 (15 September 2026), [§5.2(iii), paragraph before (5.2.9)](https://dlmf.nist.gov/5.2#iii), for the signed rising product at the negative argument as a scalar falling factorial. The statement over an arbitrary unital ring is supplied by the pinned theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [ascPochhammer_eval_neg_eq_descPochhammer](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Pochhammer.lean#L388 "ascPochhammer_eval_neg_eq_descPochhammer").
