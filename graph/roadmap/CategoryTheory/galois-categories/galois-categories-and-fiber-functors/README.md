# Galois categories and fiber functors

A Galois category admits a functor to finite sets which detects isomorphisms and respects the constructions used to cut objects into summands and to form quotients.

## Idea

For example, forgetting the action takes a finite group-set to its underlying finite set. The axioms retain what this forgetful functor sees without requiring a group to be specified in advance.

## Statements

- [The axioms of a Galois category (`CategoryTheory.GaloisCategory`)](statement.md)

## In Mathlib

- The conditions on the category alone: [`CategoryTheory.PreGaloisCategory`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Galois/Basic.lean#L66 "CategoryTheory.PreGaloisCategory").
- The conditions on the functor: [`CategoryTheory.PreGaloisCategory.FiberFunctor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Galois/Basic.lean#L83 "CategoryTheory.PreGaloisCategory.FiberFunctor").
- In a nonempty finite group-set, connectedness means transitivity: [`CategoryTheory.FintypeCat.Action.isConnected_iff_transitive`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Galois/Examples.lean#L153 "CategoryTheory.FintypeCat.Action.isConnected_iff_transitive").
