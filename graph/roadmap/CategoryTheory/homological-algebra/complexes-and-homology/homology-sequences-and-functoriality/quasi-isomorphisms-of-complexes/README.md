# Quasi-isomorphisms of complexes

In a category with zero morphisms, given a chain map between complexes of the same shape admitting homology in every degree, it is a quasi-isomorphism if for every degree its induced homology map is an isomorphism.

## Idea

The chain map itself need not be invertible. For example, adding an acyclic direct summand can change the terms without changing homology.

## Statements

- [Quasi-isomorphisms of complexes — definition](statement.md) (`QuasiIso`)

## In Mathlib

- [Use the induced map on a single short complex to test quasi-isomorphism (`CategoryTheory.ShortComplex.QuasiIso`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/ShortComplex/QuasiIso.lean#L32 "CategoryTheory.ShortComplex.QuasiIso")
- [Take retracts of quasi-isomorphisms between short complexes (`CategoryTheory.ShortComplex.quasiIso_of_retract`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/ShortComplex/Retract.lean#L28 "CategoryTheory.ShortComplex.quasiIso_of_retract")
