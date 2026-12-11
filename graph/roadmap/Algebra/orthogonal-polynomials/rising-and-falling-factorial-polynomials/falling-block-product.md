# Splitting a falling factorial into two consecutive blocks

Let $R$ be a unital ring, not necessarily commutative. Write $F_k(X)=X(X-1)\cdots(X-k+1)$ in $R[X]$, with $F_0=1$. For all natural numbers $n,m$, one has the polynomial identity

$$F_n(X)\,F_m(X-n)=F_{n+m}(X).$$

The right-hand factor of the product is obtained by substituting $X-n$ in the length-$m$ polynomial. A block of length zero contributes $1$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [descPochhammer_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Pochhammer.lean#L380 "descPochhammer_mul").
