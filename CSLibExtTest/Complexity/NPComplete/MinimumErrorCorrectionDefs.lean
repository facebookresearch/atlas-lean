/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumErrorCorrectionDefs
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : MinimumErrorCorrectionInstance) :
    minimumErrorCorrectionDec (bitEncode i) = true ↔
      WellFormed i ∧ MinimumErrorCorrectionFeasible i := by
  simp [minimumErrorCorrectionDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := MinimumErrorCorrectionInstance

/-- Holes (`2`) and positions beyond the row do not count; any entry other than `1` reads as
`false`. -/
example : mismatches [2] (fun _ : Fin 1 => true) = 0 ∧ mismatches [] (fun _ : Fin 1 => true) = 0 ∧
    mismatches [5] (fun _ : Fin 1 => true) = 1 ∧ mismatches [1] (fun _ : Fin 1 => true) = 0 := by
  decide

/-- One column, the rows `0` and `1`, bound `0`. -/
private abbrev yes : MinimumErrorCorrectionInstance := (1, [[0], [1]], 0)

/-- Two columns, the rows `00`, `01` and `10`, bound `0`. -/
private abbrev no : MinimumErrorCorrectionInstance := (2, [[0, 0], [0, 1], [1, 0]], 0)

/-- Haplotypes `0` and `1`, one row on each. -/
private theorem yes_feasible : MinimumErrorCorrectionFeasible yes :=
  ⟨![false], ![true], fun r => decide ((r : ℕ) = 1), by decide⟩

/-- The decision problem accepts `yes`. -/
example : minimumErrorCorrectionDec (bitEncode yes) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, yes_feasible⟩

/-- The three rows are pairwise different, so two haplotypes cannot match them all. -/
private theorem no_infeasible : ¬ MinimumErrorCorrectionFeasible no := by
  unfold MinimumErrorCorrectionFeasible
  decide

/-- It rejects the well-formed instance `no`. -/
example : WellFormed no ∧ minimumErrorCorrectionDec (bitEncode no) = false :=
  ⟨by unfold WellFormed; decide,
    by simp [minimumErrorCorrectionDec, bitDecode_bitEncode, no_infeasible]⟩

/-- An entry `5` is malformed; it reads as `0`, so `[[5]]` matches the haplotype `0` and the
instance is feasible. -/
example : MinimumErrorCorrectionFeasible ((1, [[5]], 0) : Inst) ∧
    minimumErrorCorrectionDec (bitEncode ((1, [[5]], 0) : Inst)) = false := by
  have hw : ¬ WellFormed ((1, [[5]], 0) : Inst) := by unfold WellFormed; decide
  exact ⟨⟨![false], ![false], fun _ => false, by decide⟩,
    by simp [minimumErrorCorrectionDec, bitDecode_bitEncode, hw]⟩

/-- A row of the wrong length is malformed. -/
example : ¬ WellFormed ((2, [[0]], 0) : Inst) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumErrorCorrectionDec [true] = false := by
  have h : bitDecode (α := MinimumErrorCorrectionInstance) [true] = none := rfl
  simp [minimumErrorCorrectionDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection
