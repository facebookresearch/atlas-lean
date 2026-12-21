# Additive functors

Let $F:C\to D$ be a functor between preadditive categories, so that parallel arrows can be added and composition is additive on each side. It is additive if for every pair of parallel arrows $f,g$ one has $F(f+g)=F(f)+F(g)$.

## Idea

The ordinary functor laws control one operation on arrows, composition. Additivity controls a different operation, which is defined only when the two arrows have the same source and target.

## Statements

- [Additive functors: definition](statement.md) — `CategoryTheory.Functor.Additive`.

## In Mathlib

- [Passing additivity from a left adjoint to its right adjoint (`right_adjoint_additive`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Adjunction/Additive.lean#L37 "CategoryTheory.Adjunction.right_adjoint_additive")
