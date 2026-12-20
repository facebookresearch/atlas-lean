# Mayer–Vietoris squares on a site

Let $J$ be a Grothendieck topology on a category $C$ with morphisms in universe $v$. Assume weak sheafification for $v$-small type-valued presheaves: the inclusion of sheaves into presheaves has a left adjoint. A Mayer–Vietoris square is a commutative square in $C$ whose left side is a monomorphism and which becomes a pushout after applying the Yoneda embedding $X\mapsto\operatorname{Hom}_C(-,X)$ followed by that left adjoint.

## Idea

The pushout is required after passage to sheaves. This lets a square express gluing into a union even if that pushout does not exist in the index category.

## Statements

- [Mayer–Vietoris squares on a site](statement.md) — `CategoryTheory.GrothendieckTopology.MayerVietorisSquare`.

## In Mathlib

- [The exact sequence in sheaf cohomology associated with the square — `CategoryTheory.GrothendieckTopology.MayerVietorisSquare.sequence_exact`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/SheafCohomology/MayerVietoris.lean#L138 "CategoryTheory.GrothendieckTopology.MayerVietorisSquare.sequence_exact")
