# Object properties

For a collection of objects $C$ equipped with morphisms, identities and composition, an object property assigns a proposition to each object of $C$. No compatibility with morphisms or isomorphisms is required.

## Idea

In sets one can test whether an object is literally a specified singleton. An isomorphic singleton need not pass that test.

## Statements

- [A predicate on objects](definition.md) (`CategoryTheory.ObjectProperty`)

## In Mathlib

- [Transport along an isomorphism](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/ObjectProperty/ClosedUnderIsomorphisms.lean#L32 "CategoryTheory.ObjectProperty.prop_of_iso")
- [Testing the two objects of a comma object](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/ObjectProperty/Comma.lean#L29 "CategoryTheory.ObjectProperty.comma")
- [Isomorphism closure of a union](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/ObjectProperty/CompleteLattice.lean#L43 "CategoryTheory.ObjectProperty.isoClosure_sup")
- [Membership of at least one zero object](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/ObjectProperty/ContainsZero.lean#L37 "CategoryTheory.ObjectProperty.ContainsZero")
- [Passing a property from a source to a target](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/ObjectProperty/InheritedFromHom.lean#L35 "CategoryTheory.ObjectProperty.InheritedFromSource")
- [The corresponding predicate on the opposite category](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/ObjectProperty/Opposite.lean#L30 "CategoryTheory.ObjectProperty.op")
