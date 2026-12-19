# Abelian Galois extensions

An extension $L/K$ is abelian Galois when it is algebraic and both normal and separable over $K$ (the minimal polynomial over $K$ of each element of $L$ splits in $L$ and has no repeated root) and all its $K$-algebra automorphisms commute under composition. No finite-degree hypothesis is part of this definition.

## Idea

For an intermediate field $E$, the automorphisms fixing $E$ form a subgroup of the Galois group. In an abelian group every subgroup is normal, so [the intermediate extension $E/K$ is itself Galois](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Galois/Abelian.lean#L27 "IsAbelianGalois.tower_bot").

## Statements

- [Commutativity of the automorphisms of a Galois extension](commutativity-of-the-automorphisms-of-a-galois-e.md) — `IsAbelianGalois`.
