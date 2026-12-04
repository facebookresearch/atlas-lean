# Finitely many algebraic elements generate a finite extension

For a field extension L/k and a finite subset S of L whose elements are algebraic over k, the intermediate field k(S) is finite-dimensional over k.

## Proof sketch

Each generator gives a finite-dimensional simple intermediate field by its nonzero minimal polynomial. Express k(S) as the finite supremum of those simple fields; successive composita of finite-dimensional intermediate fields are finite-dimensional.

## Sources

- Mathlib, pinned fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/IntermediateField/Adjoin/Basic.lean), IntermediateField.finiteDimensional_adjoin617–621; adjoin.finiteDimensional486–487; finiteDimensional_sup79–85 and finiteDimensional_iSup_of_finite136–145.
