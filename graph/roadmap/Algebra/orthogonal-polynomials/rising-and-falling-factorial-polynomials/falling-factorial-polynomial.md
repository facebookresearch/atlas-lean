# The falling factorial as a polynomial over a ring

Let $R$ be a unital ring, not necessarily commutative, and let $X$ be the central indeterminate of $R[X]$. The **falling factorial polynomial** of length $n\in\mathbb N$ has the successive factors $X-j$ for $j=0,\ldots,n-1$, in that order:

$$F_0(X)=1,\qquad F_n(X)=X(X-1)\cdots(X-n+1)\quad(n\ge1).$$

The integer constants are interpreted in $R$. Equivalently the defining recursion starts with the constant polynomial $1$ and sets $F_{n+1}(X)=X F_n(X-1)$, where $X-1$ is substituted into $F_n$.

## Sources

- NIST, *Digital Library of Mathematical Functions*, release 1.2.8 (15 September 2026), [§26.1, (26.1.1)](https://dlmf.nist.gov/26.1.E1), for the scalar falling-product notation. The ring-valued coefficient generality and polynomial recursion are from the pinned definition.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [descPochhammer](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Pochhammer.lean#L265 "descPochhammer").
