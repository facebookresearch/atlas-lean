# Splitting a rising factorial into two consecutive blocks

Let $S$ be a unital semiring, not necessarily commutative. Write $A_k(X)=X(X+1)\cdots(X+k-1)$ in $S[X]$, with $A_0=1$. For all natural numbers $n,m$, one has the polynomial identity

$$A_n(X)\,A_m(X+n)=A_{n+m}(X).$$

The second block starts at $X+n$, not at $X+m$. The shift is polynomial substitution, and either block may be empty.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [ascPochhammer_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Pochhammer.lean#L146 "ascPochhammer_mul").
