/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeProcessorNoWaitFlowShopDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorNoWaitFlowShop

open NoWaitFlowShopScheduling (NoWaitFlowShopSchedulingInstance NoWaitFlowShopSchedulingFeasible
  IsFlowShopSchedule taskLength)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : NoWaitFlowShopScheduling.NoWaitFlowShopSchedulingInstance) :
    threeProcessorNoWaitFlowShopDec (bitEncode i) = true ↔
      WellFormed i ∧ NoWaitFlowShopScheduling.NoWaitFlowShopSchedulingFeasible i := by
  simp [threeProcessorNoWaitFlowShopDec, bitDecode_bitEncode]

/-- Two half-open intervals are disjoint when one ends before the other starts. -/
private theorem ico_disjoint {a b c d : ℕ} (h : b ≤ c ∨ d ≤ a) :
    Disjoint (Set.Ico a b) (Set.Ico c d) := by
  refine Set.disjoint_left.2 fun x hx hy => ?_
  simp only [Set.mem_Ico] at hx hy
  omega

/-- One job runs its three unit tasks back to back at `0`, `1` and `2` and ends by `3`. -/
private theorem one_feasible : NoWaitFlowShopSchedulingFeasible (3, [[1, 1, 1]], 3) := by
  refine ⟨![![0], ![1], ![2]], ⟨⟨by decide, by unfold taskLength; decide, fun j p q hpq => ?_,
    by unfold taskLength; decide⟩, by unfold taskLength; decide⟩, by unfold taskLength; decide⟩
  apply ico_disjoint
  fin_cases j; fin_cases p <;> fin_cases q <;> simp_all [taskLength]

/-- The decision problem accepts the job with deadline `3`. -/
example : threeProcessorNoWaitFlowShopDec (bitEncode ((3, [[1, 1, 1]], 3) :
    NoWaitFlowShopSchedulingInstance)) = true := by
  have hw : WellFormed ((3, [[1, 1, 1]], 3) : NoWaitFlowShopSchedulingInstance) := by
    unfold WellFormed NoWaitFlowShopScheduling.WellFormed; decide
  simp [threeProcessorNoWaitFlowShopDec, bitDecode_bitEncode, hw, one_feasible]

/-- The third task starts at `2` at the earliest and ends after the deadline `2`: the
well-formed instance is rejected. -/
example : WellFormed ((3, [[1, 1, 1]], 2) : NoWaitFlowShopSchedulingInstance) ∧
    threeProcessorNoWaitFlowShopDec (bitEncode ((3, [[1, 1, 1]], 2) :
      NoWaitFlowShopSchedulingInstance)) = false := by
  have hf : ¬ NoWaitFlowShopSchedulingFeasible (3, [[1, 1, 1]], 2) := by
    rintro ⟨σ, ⟨⟨-, -, -, hD⟩, hflow⟩, -⟩
    have h0 := hflow 0 0 1 rfl
    have h1 := hflow 0 1 2 rfl
    have e := hD 2 0
    simp [taskLength] at h0 h1 e
    omega
  exact ⟨by unfold WellFormed NoWaitFlowShopScheduling.WellFormed; decide,
    by simp [threeProcessorNoWaitFlowShopDec, bitDecode_bitEncode, hf]⟩

/-- Two processors are malformed here, although the general problem accepts the instance. -/
example : NoWaitFlowShopScheduling.WellFormed ((2, [[1, 1]],
    2) : NoWaitFlowShopSchedulingInstance) ∧
    NoWaitFlowShopSchedulingFeasible (2, [[1, 1]], 2) ∧
    ¬ WellFormed ((2, [[1, 1]], 2) : NoWaitFlowShopSchedulingInstance) := by
  refine ⟨by unfold NoWaitFlowShopScheduling.WellFormed; decide, ⟨![![0], ![1]],
    ⟨⟨by decide, by unfold taskLength; decide, fun j p q hpq => ?_, by unfold taskLength; decide⟩,
      by unfold taskLength; decide⟩, by unfold taskLength; decide⟩, fun h => absurd h.2 (by decide)⟩
  apply ico_disjoint
  fin_cases j; fin_cases p <;> fin_cases q <;> simp_all [taskLength]

/-- A job listing two tasks on three processors is malformed. -/
example : ¬ WellFormed ((3, [[1, 1]], 3) : NoWaitFlowShopSchedulingInstance) := by
  unfold WellFormed NoWaitFlowShopScheduling.WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : threeProcessorNoWaitFlowShopDec [true] = false := by
  have h : bitDecode (α :=
      NoWaitFlowShopScheduling.NoWaitFlowShopSchedulingInstance) [true] = none := rfl
  simp [threeProcessorNoWaitFlowShopDec, h]

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorNoWaitFlowShop
