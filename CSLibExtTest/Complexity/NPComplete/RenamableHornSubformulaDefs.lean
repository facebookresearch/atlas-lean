/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RenamableHornSubformulaDefs

namespace MetaMathlibExt.Complexity.NPComplete.RenamableHornSubformula

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open Cslib.Logic.LegacyPL Cslib.Algorithms.SAT.Horn

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : RenamableHornSubformulaInstance) :
    renamableHornSubformulaDec (bitEncode i) = true ↔ WellFormed i ∧ RenamableHornSubformulaFeasible i := by
  simp [renamableHornSubformulaDec, bitDecode_bitEncode]

/-- `switch` flips the sign of every literal of a switched variable. -/
example : switch (fun v => v == 0) [[(0, true), (1, false)]] = [[(0, false), (1, false)]] := by
  decide

/-- The clause `x₀ ∨ x₁` is not Horn, but switching `x₀` makes it Horn. -/
example : ¬ IsHorn [[(0, true), (1, true)]] ∧
    IsHorn (switch (fun v => v == 0) [[(0, true), (1, true)]]) := by
  decide

/-- One clause with one positive literal is already Horn. -/
example :
    renamableHornSubformulaDec
        (bitEncode ((1, [[(0, true)]], 1) : RenamableHornSubformulaInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, [[(0, true)]], List.Sublist.refl _, le_rfl,
    fun _ => false, by decide⟩

/-- A formula with one clause has no subformula of two clauses. -/
example :
    WellFormed ((1, [[(0, true)]], 2) : RenamableHornSubformulaInstance) ∧
      renamableHornSubformulaDec
        (bitEncode ((1, [[(0, true)]], 2) : RenamableHornSubformulaInstance)) = false := by
  have hf : ¬ RenamableHornSubformulaFeasible
      ((1, [[(0, true)]], 2) : RenamableHornSubformulaInstance) := by
    rintro ⟨C', hsub, hlen, -⟩
    have := hsub.length_le
    simp at this hlen
    omega
  exact ⟨by unfold WellFormed; decide,
    by simp [renamableHornSubformulaDec, bitDecode_bitEncode, hf]⟩

/-- The bound `0` is malformed, although the empty subformula is Horn. -/
example :
    RenamableHornSubformulaFeasible ((1, [[(0, true)]], 0) : RenamableHornSubformulaInstance) ∧
      renamableHornSubformulaDec
        (bitEncode ((1, [[(0, true)]], 0) : RenamableHornSubformulaInstance)) = false := by
  have hw : ¬ WellFormed ((1, [[(0, true)]], 0) : RenamableHornSubformulaInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨[], List.nil_sublist _, le_rfl, fun _ => false, by decide⟩,
    by simp [renamableHornSubformulaDec, bitDecode_bitEncode, hw]⟩

/-- A clause of four literals, and a repeated clause, are malformed. -/
example :
    ¬ WellFormed ((4, [[(0, true), (1, true), (2, true), (3, true)]], 1) :
        RenamableHornSubformulaInstance) ∧
      ¬ WellFormed ((1, [[(0, true)], [(0, true)]], 1) : RenamableHornSubformulaInstance) := by
  constructor <;> (unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : renamableHornSubformulaDec [true] = false := by
  have h : bitDecode (α := RenamableHornSubformulaInstance) [true] = none := rfl
  simp [renamableHornSubformulaDec, h]

end MetaMathlibExt.Complexity.NPComplete.RenamableHornSubformula
