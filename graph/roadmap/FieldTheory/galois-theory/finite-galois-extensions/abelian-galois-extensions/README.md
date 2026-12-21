# Abelian Galois extensions

An extension $L/K$ is abelian Galois when it is algebraic and both normal and separable over $K$ (the minimal polynomial over $K$ of each element of $L$ splits in $L$ and has no repeated root) and all its $K$-algebra automorphisms commute under composition. No finite-degree hypothesis is part of this definition.

## Idea

The infinite Galois correspondence pairs an intermediate field $E$ with the closed subgroup $H$ of automorphisms fixing $E$. The [normality criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Galois/Infinite.lean#L257 "InfiniteGalois.normal_iff_isGalois") says that $E/K$ is Galois exactly when $H$ is normal. Every subgroup of an abelian group is normal, so [each intermediate field is Galois over the base](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Galois/Abelian.lean#L27 "IsAbelianGalois.tower_bot").

## Statements

- [Commutativity of the automorphisms of a Galois extension](commutativity-of-the-automorphisms-of-a-galois-e.md) — `IsAbelianGalois`.
