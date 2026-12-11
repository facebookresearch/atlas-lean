# Evaluating a falling factorial by translating a rising factorial

Let $R$ be a unital ring, not necessarily commutative. For $k\ge0$ put $A_k(X)=X(X+1)\cdots(X+k-1)$ and $F_k(X)=X(X-1)\cdots(X-k+1)$ in $R[X]$. Both empty products equal $1$. For every $r\in R$ and every $n\in\mathbb N$,

$$F_n(r)=A_n(r-n+1).$$

The subtraction is in $R$ after casting $n$ into the ring. The equality is between values at the indicated arguments; it requires no ordering on $R$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [descPochhammer_eval_eq_ascPochhammer](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Pochhammer.lean#L370 "descPochhammer_eval_eq_ascPochhammer").
