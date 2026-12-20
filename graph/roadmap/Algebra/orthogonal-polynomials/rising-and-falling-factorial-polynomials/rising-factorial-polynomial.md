# The rising factorial as a polynomial over a semiring

Let $S$ be a unital semiring, not necessarily commutative, and let $X$ be the central indeterminate of $S[X]$. The **rising factorial polynomial** of length $n\in\mathbb N$ starts at $X$ and uses $n$ factors with successive increments of $1$:

$$A_0(X)=1,\qquad A_n(X)=X(X+1)\cdots(X+n-1)\quad(n\ge1).$$

Here $X+j$ means $X$ plus the constant given by the natural number $j$ in $S$. The defining recursion is $A_{n+1}(X)=X A_n(X+1)$, where $A_n(X+1)$ denotes polynomial substitution.

## Sources

- NIST, *Digital Library of Mathematical Functions*, release 1.2.8 (15 September 2026), [§5.2(iii), (5.2.4)](https://dlmf.nist.gov/5.2.E4), for the empty and nonempty rising products in a real or complex scalar variable. The polynomial-valued definition over a semiring is the pinned declaration.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [ascPochhammer](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Pochhammer.lean#L51 "ascPochhammer").
