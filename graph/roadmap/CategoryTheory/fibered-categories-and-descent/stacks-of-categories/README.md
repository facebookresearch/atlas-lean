# Stacks of categories

Fix a Grothendieck topology and a contravariant category-valued pseudofunctor. It is a stack if it is a prestack and every descent datum on every covering sieve comes, up to isomorphism, from an object over the covered object. Being a prestack here means that, for every two objects in the same fibre, morphisms between their pullbacks form a sheaf on the slice site.

## Idea

Line bundles illustrate the two gluing problems: local bundles need transition isomorphisms satisfying a cocycle condition, whereas maps between already glued bundles can be checked on a cover.

## Statements

- [Stacks of categories: definition](statement.md) (`CategoryTheory.Pseudofunctor.IsStack`)

## In Mathlib

- [Checking the stack condition on a precoverage (`of_precoverage`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Descent/Precoverage.lean#L407 "CategoryTheory.Pseudofunctor.IsStack.of_precoverage")
