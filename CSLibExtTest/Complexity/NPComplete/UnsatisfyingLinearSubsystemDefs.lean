/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnsatisfyingLinearSubsystemDefs
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.Complexity.NPComplete.UnsatisfyingLinearSubsystem

open MetaMathlibExt.Complexity.NPComplete.MinimumWeightSolutionToLinearEquations
  (MinimumWeightSolutionToLinearEquationsInstance intOf)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MinimumWeightSolutionToLinearEquationsInstance) :
    unsatisfyingLinearSubsystemDec (bitEncode i) = true ↔
      WellFormed i ∧ UnsatisfyingLinearSubsystemFeasible i := by
  simp [unsatisfyingLinearSubsystemDec, bitDecode_bitEncode]

/-- `rowValue` evaluates `a · x`; a missing coefficient reads as `0`. -/
example : rowValue [(3, 1)] (fun _ : Fin 1 => (5 : ℚ)) = 10 ∧
    rowValue [] (fun _ : Fin 1 => (5 : ℚ)) = 0 := by
  norm_num [rowValue, intOf]

/-- Two copies of `2x = 1` with `K = 1`: the rational `x = 1/2` satisfies both, so none is left
unsatisfied. -/
example : unsatisfyingLinearSubsystemDec (bitEncode
    ((1, [([(2, 0)], (1, 0)), ([(2, 0)], (1, 0))], 1) :
      MinimumWeightSolutionToLinearEquationsInstance)) = true := by
  have hw : WellFormed ((1, [([(2, 0)], (1, 0)), ([(2, 0)], (1, 0))], 1) :
      MinimumWeightSolutionToLinearEquationsInstance) := by unfold WellFormed; decide
  have hf : UnsatisfyingLinearSubsystemFeasible
      ((1, [([(2, 0)], (1, 0)), ([(2, 0)], (1, 0))], 1) :
        MinimumWeightSolutionToLinearEquationsInstance) := by
    refine ⟨fun _ => 1 / 2, ?_⟩
    norm_num [rowValue, intOf]
  simp [unsatisfyingLinearSubsystemDec, bitDecode_bitEncode, hw, hf]

/-- Two copies of `0 · x = 1` are both unsatisfied by every `x`, more than `K = 1`. -/
private theorem zero_rows_infeasible : ¬ UnsatisfyingLinearSubsystemFeasible
    ((1, [([(0, 0)], (1, 0)), ([(0, 0)], (1, 0))], 1) :
      MinimumWeightSolutionToLinearEquationsInstance) := by
  rintro ⟨x, h⟩
  simp [rowValue, intOf] at h

/-- The decision problem rejects the well-formed instance of two copies of `0 · x = 1`. -/
example : WellFormed ((1, [([(0, 0)], (1, 0)), ([(0, 0)], (1, 0))], 1) :
      MinimumWeightSolutionToLinearEquationsInstance) ∧
    unsatisfyingLinearSubsystemDec (bitEncode
      ((1, [([(0, 0)], (1, 0)), ([(0, 0)], (1, 0))], 1) :
        MinimumWeightSolutionToLinearEquationsInstance)) = false :=
  ⟨by unfold WellFormed; decide,
    by simp [unsatisfyingLinearSubsystemDec, bitDecode_bitEncode, zero_rows_infeasible]⟩

/-- The bound must be positive, although `x = 1` satisfies `x = 1` and leaves `0` unsatisfied. -/
example : UnsatisfyingLinearSubsystemFeasible
      ((1, [([(1, 0)], (1, 0))], 0) : MinimumWeightSolutionToLinearEquationsInstance) ∧
    ¬ WellFormed ((1, [([(1, 0)], (1, 0))], 0) :
      MinimumWeightSolutionToLinearEquationsInstance) :=
  ⟨⟨fun _ => 1, by simp [rowValue, intOf]⟩, by unfold WellFormed; decide⟩

/-- A row with an extra coefficient is malformed, although coefficients past `n` are never read. -/
example : ¬ WellFormed ((1, [([(1, 0), (0, 0)], (1, 0))], 1) :
    MinimumWeightSolutionToLinearEquationsInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : unsatisfyingLinearSubsystemDec [true] = false := by
  have h : bitDecode (α := MinimumWeightSolutionToLinearEquationsInstance) [true] = none := rfl
  simp [unsatisfyingLinearSubsystemDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnsatisfyingLinearSubsystem
