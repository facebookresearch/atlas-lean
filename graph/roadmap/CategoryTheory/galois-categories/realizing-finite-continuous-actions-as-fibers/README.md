# Realizing finite continuous actions as fibers

Every continuous action of the automorphism group of a fiber functor on a finite discrete set occurs, up to equivariant isomorphism, on the fiber of an object.

## Idea

A transitive finite action can be described by a coset space for an open stabilizer. Once those actions are realized, coproducts assemble their orbits into the given finite action.

## Statements

- [Lifting a finite continuous action to a Galois category (`CategoryTheory.PreGaloisCategory.exists_lift_of_continuous`)](statement.md)

## In Mathlib

- The action on each fiber and its equivariant maps: [`CategoryTheory.PreGaloisCategory.functorToAction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Galois/Action.lean#L35 "CategoryTheory.PreGaloisCategory.functorToAction").
- Equivariant maps between fibers lift to morphisms: [`CategoryTheory.PreGaloisCategory.functorToAction_full`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Galois/Full.lean#L91 "CategoryTheory.PreGaloisCategory.functorToAction_full").
