/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaximumSatisfyingLinearSubsystemDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.MaximumSatisfyingLinearSubsystem

open MetaMathlibExt.Complexity.NPComplete.MinimumWeightSolutionToLinearEquations
  (MinimumWeightSolutionToLinearEquationsInstance intOf)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MinimumWeightSolutionToLinearEquationsInstance) :
    maximumSatisfyingLinearSubsystemDec (bitEncode i) = true ↔
      WellFormed i ∧ MaximumSatisfyingLinearSubsystemFeasible i := by
  simp [maximumSatisfyingLinearSubsystemDec, bitDecode_bitEncode]

/-- One variable and the equations `y = bₖ`, with the bound `K`. -/
private abbrev eqs (bs : List ℕ) (K : ℕ) : MinimumWeightSolutionToLinearEquationsInstance :=
  (1, bs.map fun b => ([(1, 0)], (b, 0)), K)

/-- `y = 1` satisfies its one equation. -/
private theorem one_feasible : MaximumSatisfyingLinearSubsystemFeasible (eqs [1] 1) :=
  ⟨fun _ => 1, by simp [intOf]⟩

/-- No `y` satisfies both `y = 1` and `y = 2`. -/
private theorem two_infeasible : ¬ MaximumSatisfyingLinearSubsystemFeasible (eqs [1, 2] 2) := by
  rintro ⟨x, hx⟩
  simp only [List.map_cons, List.map_nil, List.countP_cons, List.countP_nil] at hx
  simp only [Fin.sum_univ_one, intOf] at hx
  split_ifs at hx with h1 h2 <;> simp_all

/-- The decision problem accepts the encoding of `eqs [1] 1`. -/
example : maximumSatisfyingLinearSubsystemDec (bitEncode (eqs [1] 1)) = true := by
  have hw : WellFormed (eqs [1] 1) := by unfold WellFormed; decide
  simp [maximumSatisfyingLinearSubsystemDec, bitDecode_bitEncode, hw, one_feasible]

/-- It rejects the encoding of the well-formed instance `eqs [1, 2] 2`. -/
example : WellFormed (eqs [1, 2] 2) ∧
    maximumSatisfyingLinearSubsystemDec (bitEncode (eqs [1, 2] 2)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [maximumSatisfyingLinearSubsystemDec, bitDecode_bitEncode, two_infeasible]

/-- Unlike MINIMUM WEIGHT SOLUTION TO LINEAR EQUATIONS, `K` may exceed `m`: `K = 2` with one
variable is well formed here and not there. -/
example : WellFormed (eqs [1, 1] 2) ∧
    ¬ MinimumWeightSolutionToLinearEquations.WellFormed (eqs [1, 1] 2) := by
  unfold WellFormed MinimumWeightSolutionToLinearEquations.WellFormed; decide

/-- Malformed: a row of length `2` with `m = 1`. The feasibility predicate reads only the first
entry and accepts the instance. -/
example : MaximumSatisfyingLinearSubsystemFeasible (1, [([(1, 0), (5, 0)], (1, 0))], 1) ∧
    ¬ WellFormed ((1, [([(1, 0), (5, 0)], (1, 0))], 1) :
      MinimumWeightSolutionToLinearEquationsInstance) ∧
    maximumSatisfyingLinearSubsystemDec (bitEncode ((1, [([(1, 0), (5, 0)], (1, 0))], 1) :
      MinimumWeightSolutionToLinearEquationsInstance)) = false := by
  have hw : ¬ WellFormed ((1, [([(1, 0), (5, 0)], (1, 0))], 1) :
      MinimumWeightSolutionToLinearEquationsInstance) := by unfold WellFormed; decide
  exact ⟨⟨fun _ => 1, by simp [intOf]⟩, hw,
    by simp [maximumSatisfyingLinearSubsystemDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: `K = 0`. -/
example : ¬ WellFormed (eqs [1] 0) := by unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : maximumSatisfyingLinearSubsystemDec [true] = false := by
  have h : bitDecode (α := MinimumWeightSolutionToLinearEquationsInstance) [true] = none := rfl
  simp [maximumSatisfyingLinearSubsystemDec, h]

end MetaMathlibExt.Complexity.NPComplete.MaximumSatisfyingLinearSubsystem
