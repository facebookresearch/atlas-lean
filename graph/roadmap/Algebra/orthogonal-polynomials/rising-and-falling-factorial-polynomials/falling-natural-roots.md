# Natural-number roots of a falling factorial in any ring

Let $R$ be a unital ring, not necessarily commutative. Write $F_k(X)=X(X-1)\cdots(X-k+1)$ in $R[X]$, with $F_0=1$. If $k,n\in\mathbb N$ satisfy $k<n$, then

$$F_n(k\cdot1_R)=0.$$

This assertion gives roots; it does not say that there are no others. It holds without a characteristic-zero or no-zero-divisors assumption.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [descPochhammer_eval_natCast_of_lt](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Pochhammer.lean#L454 "descPochhammer_eval_natCast_of_lt").
