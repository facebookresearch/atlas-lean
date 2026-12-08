/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.StringFoldingDefs
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.StringFolding

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when the decided proposition holds. -/
private theorem dec_bitEncode (d : ℕ) (i : StringFoldingInstance) :
    stringFoldingDec d (bitEncode i) = true ↔
      WellFormed i ∧ StringFoldingFeasible d i := by
  simp [stringFoldingDec, bitDecode_bitEncode]

/-- The unit square fold of four residues in `ℤ²`: `(0, 0)`, `(1, 0)`, `(1, 1)`, `(0, 1)`. -/
private def square : Fin 4 → StatMech.Lattice.Site 2 := ![![0, 0], ![1, 0], ![1, 1], ![0, 1]]

/-- The square fold is a folding of `0 0 0 0`: it is one-to-one and steps to an adjacent site
each time. -/
private theorem square_isFolding : IsFolding 2 [0, 0, 0, 0] square := by
  unfold IsFolding HPFolding.IsFolding
  simp only [StatMech.Lattice.hypercubicLattice_adj]
  decide

/-- Residues `0` and `3` of `0 0 0 0` are not consecutive, carry equal symbols and sit at the
adjacent sites `(0, 0)` and `(0, 1)`: one contact. -/
example : stringFoldingDec 2 (bitEncode (([0, 0, 0, 0], 1) : StringFoldingInstance)) = true := by
  refine (dec_bitEncode 2 _).2 ⟨Nat.one_pos, square, square_isFolding, ?_⟩
  refine Finset.card_pos.2 ⟨(0, 3), ?_⟩
  simp only [contacts, Finset.mem_filter, Finset.mem_univ, true_and,
    StatMech.Lattice.hypercubicLattice_adj]
  decide

/-- A string of two residues has no pair `a + 1 < b`, so no contact: bound `1` fails. -/
private theorem two_infeasible (d : ℕ) :
    ¬ StringFoldingFeasible d (([0, 0], 1) : StringFoldingInstance) := by
  rintro ⟨f, -, hK⟩
  have hempty : contacts d [0, 0] f = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun ab hab => ?_
    simp only [contacts, Finset.mem_filter] at hab
    have := ab.2.isLt
    simp at this
    omega
  change 1 ≤ (contacts d [0, 0] f).card at hK
  rw [hempty] at hK
  simp at hK

/-- The decision problem rejects `0 0` with bound `1` in every dimension. -/
example (d : ℕ) : stringFoldingDec d (bitEncode (([0, 0], 1) : StringFoldingInstance)) = false := by
  cases hd : stringFoldingDec d (bitEncode (([0, 0], 1) : StringFoldingInstance))
  · rfl
  · exact absurd ((dec_bitEncode d _).1 hd).2 (two_infeasible d)

/-- Contacts need equal symbols: in `0 0 0 1` folded as the square, residues `0` and `3` are
adjacent but carry `0` and `1`. -/
example : (0, 3) ∉ contacts 2 [0, 0, 0, 1] square := by
  simp [contacts]

/-- Malformed: the bound `0` for the empty string. The empty folding has `0 ≥ 0` contacts, so the
feasibility predicate alone accepts the instance; `WellFormed` requires `0 < K`. -/
example : StringFoldingFeasible 2 (([], 0) : StringFoldingInstance) ∧
    stringFoldingDec 2 (bitEncode (([], 0) : StringFoldingInstance)) = false := by
  refine ⟨⟨Fin.elim0, ⟨fun a => a.elim0, fun a => a.elim0⟩, Nat.zero_le _⟩, ?_⟩
  cases hd : stringFoldingDec 2 (bitEncode (([], 0) : StringFoldingInstance))
  · rfl
  · exact absurd ((dec_bitEncode 2 _).1 hd).1 (lt_irrefl 0)

/-- A lone continuation bit is a truncated instance encoding. -/
example (d : ℕ) : stringFoldingDec d [true] = false := by
  have h : bitDecode (α := StringFoldingInstance) [true] = none := rfl
  simp [stringFoldingDec, h]

end MetaMathlibExt.Complexity.NPComplete.StringFolding
