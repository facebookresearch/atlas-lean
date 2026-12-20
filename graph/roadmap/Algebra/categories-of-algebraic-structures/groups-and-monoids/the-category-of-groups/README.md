# The category of groups

The objects are groups in a fixed universe. The arrows are group homomorphisms; identities are identity maps and composition is composition of the underlying maps.

## Idea

The group operation need not commute. The same objects can also be written using additive notation.

## Statements

- [The category of groups — definition](statement.md) (`GrpCat`)

## In Mathlib

- [Convert multiplicative group notation to additive notation by an equivalence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/Grp/EquivalenceGroupAddGroup.lean#L72 "groupAddGroupEquivalence")
- [Replace small groups by smaller isomorphic carriers functorially](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/Grp/Shrink.lean#L36 "GrpCat.shrinkFunctor")
- [Lifting universes neither adds nor removes homomorphisms](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/Grp/Ulift.lean#L83 "GrpCat.uliftFunctorFullyFaithful")
- [Characterise the zero object as a group with one element](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/Grp/Zero.lean#L48 "GrpCat.isZero_iff_subsingleton")
