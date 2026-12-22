# Homomorphisms of graded algebras

Let $A,B$ be semiring algebras over a commutative semiring $R$, both graded by the same additive monoid $I$ with decidable equality. Write $A_i,B_i$ for their degree-$i$ submodules. A graded algebra homomorphism is an $R$-algebra map $f:A\to B$ with $f(x)\in B_i$ for every $i\in I$ and $x\in A_i$.

## Idea

Grade the polynomial algebra $R[X]$ over a nonzero commutative ring $R$ by degree. Substitution of $X+1$ for $X$ fixes every scalar, but takes the homogeneous element $X$ to a sum of terms of degrees one and zero. It is an algebra homomorphism, not a graded one.

## Statements

- [Homomorphisms of graded algebras — definition](statement.md) (`GradedAlgHom`)

## In Mathlib

- [Express preservation of homogeneous components for a function-like type](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GradedFunLike.lean#L28 "GradedFunLike")
- [The underlying graded ring homomorphism preserves the degree of each homogeneous element](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/RingHom.lean#L46 "GradedRingHom")
