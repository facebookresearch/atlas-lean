# Reading a named tuple in column order

Let $U$ be a finite set of attributes and $D$ a set of values. Write a named tuple with
exact domain $U$ as a function $t : U \to D$. Put $n = |U|$ and $[n] = \{0,\ldots,n-1\}$,
with $[0] = \varnothing$. A positional tuple of arity $n$ is a function $x : [n] \to D$.

For a numbering $p : U \to [n]$ that uses each position exactly once, the tuple
bijection $C_p : D^U \to D^{[n]}$ and its inverse are given by

$$
C_p(t)(i) = t(p^{-1}(i)), \qquad C_p^{-1}(x)(a) = x(p(a))
$$

for $i \in [n]$ and $a \in U$. This includes the empty schema.

## Depends on

- [Finite set](../../../SetTheory/finite-sets/finite-set.md)
- [Cardinality of a finite set](../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md)
- [Bijective function](../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)
- [Tuple over a schema](../relational-algebra/is-over.md)

## Sources

- Mathlib, [Equiv.arrowCongr](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Equiv/Defs.lean#L453-L457), with $p$ on attributes and the identity on $D$.
- D. L. Poole and A. K. Mackworth, [*Artificial Intelligence: Foundations of Computational Agents*](https://artint.info/2e/html2e/ArtInt2e.A1.S3.html), 2nd ed. (Cambridge University Press, 2017; authors' online edition), §A.3, definition of a tuple before Example A.2, for indexing by variables rather than by integers.
