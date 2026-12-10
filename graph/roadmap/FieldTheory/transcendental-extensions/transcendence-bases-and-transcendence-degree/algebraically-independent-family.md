# Algebraically independent family

Let $K/k$ be a field extension and let $(x_i)_{i \in I}$ be a family of elements of $K$, indexed by an arbitrary set
$I$, which may be empty or infinite. Write $k[X_i ; i \in I]$ for the polynomial ring over $k$ with one variable $X_i$
for each $i \in I$. The family is *algebraically independent over $k$* when the $k$-algebra homomorphism
$k[X_i ; i \in I] \to K$ sending each $X_i$ to $x_i$ is injective, and *algebraically dependent over $k$* when it is
not.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)

## Remarks

- Milne first gives the definition for finitely many elements $\alpha_1, \dots, \alpha_n$ of a field $\Omega$
  containing $F$, through the kernel of the evaluation map $F[X_1, \dots, X_n] \to \Omega$, and then calls an
  infinite set algebraically independent when each of its finite subsets is. A subset of $K$ is algebraically
  independent when the family of its elements, indexed by the subset itself, is.
- Mathlib's [`AlgebraicIndependent`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AlgebraicIndependent/Defs.lean#L53 "AlgebraicIndependent")
  defines the same injectivity condition more generally, for a family in a commutative algebra over a commutative
  ring.

## Sources

- The Stacks Project, Section 9.26 (Transcendence), Definition 9.26.1, first clause, Tag 030E,
  <https://stacks.math.columbia.edu/tag/030E> (read 10 December 2026; the tag last changed in commit 9cee969,
  23 January 2022).
- J. S. Milne, *Fields and Galois Theory*, version 5.10 (September 2022), Chapter 9 (Transcendental Extensions),
  section "Algebraic independence", p. 113, <https://www.jmilne.org/math/CourseNotes/FT.pdf>.
