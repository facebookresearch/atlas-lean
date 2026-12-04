# Linear disjointness across a purely inseparable base extension

Let K/E/F be a compatible tower of fields with E/F purely inseparable, and let S be an intermediate field of K/F separable over F. Then S and E are linearly disjoint over F inside K.

## Proof sketch

Choose an F-basis of S. For a finite putative E-linear relation, raise its coefficients to one common characteristic power so they lie in F. The corresponding power images of the separable basis remain F-linearly independent, so all raised coefficients vanish and injectivity of Frobenius forces the original coefficients to vanish.

## Sources

- Mathlib, pinned fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PurelyInseparable/Tower.lean), IntermediateField.linearDisjoint_of_isPurelyInseparable_of_isSeparable95–101; LinearIndependent.map_of_isPurelyInseparable_of_isSeparable58–86.
