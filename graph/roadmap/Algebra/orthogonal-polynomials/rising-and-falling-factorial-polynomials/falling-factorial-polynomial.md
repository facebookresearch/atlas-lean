# The falling factorial as a polynomial over a ring

Let $S$ be a ring with identity, not necessarily commutative, and let $X$ be the central indeterminate in $S[X]$. For $n\in\mathbb N$ the **falling factorial polynomial** $D_n$ is defined by substitution:

$$
D_0(X)=1,\qquad D_{n+1}(X)=X D_n(X-1).
$$

In product notation this is $X(X-1)\cdots(X-n+1)$ for $n\geq 1$, with the integers interpreted as constants in $S$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [descPochhammer](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Pochhammer.lean#L265 "descPochhammer").
