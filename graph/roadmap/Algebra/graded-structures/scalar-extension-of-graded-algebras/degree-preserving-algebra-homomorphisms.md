# Degree-preserving algebra homomorphisms

Let $R$ be a commutative semiring and $I$ an additive monoid with decidable equality. Let $A$ and $B$ be unital $R$-algebras, not necessarily commutative, internally graded by $R$-submodules $(A_i)_{i\in I}$ and $(B_i)_{i\in I}$. A **graded $R$-algebra homomorphism** is a unital $R$-algebra map $f:A\to B$ such that

$$a\in A_i\quad\Longrightarrow\quad f(a)\in B_i$$

for every $i\in I$. The source and target degrees use the same index; there is no degree shift.

## Sources

- D. Murfet, [*Graded Rings and Modules*](https://therisingsea.org/notes/GradedModules.pdf), 16 May 2006, Definition 1, p. 1, for preservation of degree by a homomorphism of nonnegatively graded commutative rings. The scalar compatibility and semiring generality here are part of the pinned definition.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [GradedAlgHom](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/AlgHom.lean#L30 "GradedAlgHom").
