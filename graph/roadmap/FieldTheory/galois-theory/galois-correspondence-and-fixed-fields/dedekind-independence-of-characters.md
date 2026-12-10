# Dedekind's independence of characters

Let $G$ be a group and $F$ a field. View distinct homomorphisms $\chi_1,\ldots,\chi_m:G\to F^\times$ as $F$-valued functions. If $a_1,\ldots,a_m\in F$ satisfy $\sum_{i=1}^m a_i\chi_i(x)=0$ at every $x\in G$, then every $a_i$ is zero.

## Remarks

The [Mathlib independence theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/LinearIndependent/Basic.lean#L516 "linearIndependent_monoidHom") allows any set with a multiplication and a two-sided identity as the source, without requiring associativity or inverses, and a commutative integral domain as the target. It treats all maps preserving multiplication and the identity as a linearly independent family of functions. Here the source is a group, so each such map takes its values in the units of the field.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 5, Theorem 5.14, p. 67.
- Keith Conrad, [*Linear Independence of Characters*](https://kconrad.math.uconn.edu/blurbs/galoistheory/linearchar.pdf), PDF of 5 April 2026, Theorem 2.1, pp. 1–2 (with the abelian-group convention of §1).
