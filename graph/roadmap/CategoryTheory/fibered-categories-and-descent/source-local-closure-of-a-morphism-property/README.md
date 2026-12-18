# Source-local closure of a morphism property

Given a precoverage and a morphism class $P$, its source-local closure is the least class containing $P$ that is invariant under isomorphism of arrows and has the following property for every covering presieve of the source of $f$: it contains $f$ exactly when it contains every composite of $f$ after an arrow in the presieve.

## Idea

Starting with local models such as open immersions, this construction allows maps assembled from those models on a source cover. It does not require one model to describe the entire source at once.

## Statements

- [Source-local closure of a morphism property: definition](statement.md) (`CategoryTheory.MorphismProperty.sourceLocalClosure`)

## In Mathlib

- [Local properties of morphisms and local closure (`IsLocalAtSource`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/MorphismProperty/Local.lean#L155 "CategoryTheory.MorphismProperty.IsLocalAtSource")
