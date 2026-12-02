/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.StaticAnalysis.DifferenceBoundMatrix

/-!
# Difference-bound matrices and octagons

Octagons are the sets obtained by signed concretization of coherent difference-bound matrices.
The scalar type is an additive commutative group equipped with a linear order, such as
`ℤ`, `ℚ`, or `ℝ`. The signed matrix has `(2 * n) ^ 2` positions. This is a representation of
constraints, not a storage implementation or an algorithm for closure or satisfiability.

Background, not stated by the declarations here: over `ℤ`, `ℚ`, or `ℝ`, a unary bound
`v_i ≤ c` is encoded by the bound `2c` from the negative to the positive form of `i`, and when
`n = 0` the bounds are vacuous, so the only octagon consists of the unique empty assignment.

## References

- Antoine Miné, *The Octagon Abstract Domain*, Proceedings of the Eighth Working Conference
  on Reverse Engineering (WCRE 2001), IEEE, 2001, pp. 310–319, doi:10.1109/WCRE.2001.957836,
  Sections III.A–D and IV.B–E (in particular Figure 5 and Theorem 1).
-/

namespace Cslib.StaticAnalysis

variable {n : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R]

/-- **Difference-bound matrices and octagons.** Let `R` be an additive commutative group equipped
with a linear order. A set `S` of assignments to `n` variables is an octagon if
`S = octagonDomain m` for some coherent `m`. The matrix has one row and one column for each
positive and negative form of every variable, written `(i, false)` and `(i, true)` for indices
`2i` and `2i + 1`. An entry `m i j` is a bound on the value at `j` minus the value at `i`;
top means no constraint. Coherence means that reversing the pair and flipping both signs
leaves its bound unchanged. The signed concretization checks those bounds with values `s i`
and `-s i` in the two forms. In particular `v_i + v_j ≤ c` is encoded from the negative form of
`j` to the positive form of `i` and at its coherent counterpart; the same signed differences
encode the other sign choices.
(Miné, *The Octagon Abstract Domain*, Sections III.A–D and IV.B–E.) -/
public def IsOctagon (S : Set (Fin n → R)) : Prop :=
  ∃ m : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R), IsCoherent m ∧ S = octagonDomain m

/-- **Octagons as signed concretizations.** A set of assignments is an octagon exactly when
it equals the signed concretization of some coherent matrix on the doubled indices. -/
public theorem isOctagon_def {S : Set (Fin n → R)} :
    IsOctagon S ↔ ∃ m : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R),
      IsCoherent m ∧ S = octagonDomain m := .rfl

/-- **Pointwise recognition of an octagon.** A set of assignments is an octagon exactly when
it has a coherent signed matrix for which membership of every assignment agrees with membership
in the signed concretization. -/
public theorem isOctagon_iff {S : Set (Fin n → R)} :
    IsOctagon S ↔ ∃ m : Matrix (Fin n × Bool) (Fin n × Bool) (WithTop R),
      IsCoherent m ∧ ∀ s, s ∈ S ↔ s ∈ octagonDomain m := by
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, hm, fun _ => Iff.rfl⟩
  · rintro ⟨m, hm, hmem⟩
    exact ⟨m, hm, Set.ext hmem⟩

end Cslib.StaticAnalysis
