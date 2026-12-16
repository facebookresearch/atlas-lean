/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OpenShopSchedulingDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.OpenShopScheduling

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : OpenShopSchedulingInstance) :
    openShopSchedulingDec (bitEncode i) = true ↔
      NoWaitFlowShopScheduling.WellFormed i ∧ OpenShopSchedulingFeasible i := by
  simp [openShopSchedulingDec, bitDecode_bitEncode]

/-- Two half-open intervals are disjoint when one ends before the other starts. -/
private theorem ico_disjoint {a b c d : ℕ} (h : b ≤ c ∨ d ≤ a) :
    Disjoint (Set.Ico a b) (Set.Ico c d) := by
  refine Set.disjoint_left.2 fun x hx hy => ?_
  simp only [Set.mem_Ico] at hx hy
  omega

/-- Two half-open intervals sharing a point are not disjoint. -/
private theorem not_disjoint {a b c d x : ℕ} (h1 : a ≤ x) (h2 : x < b) (h3 : c ≤ x) (h4 : x < d) :
    ¬ Disjoint (Set.Ico a b) (Set.Ico c d) := fun h =>
  Set.disjoint_left.1 h ⟨h1, h2⟩ ⟨h3, h4⟩

open NoWaitFlowShopScheduling (IsOpenShopSchedule taskLength)

/-- Two jobs of two unit tasks swap processors at time `1` and meet the deadline `2`. -/
private theorem swap_feasible : OpenShopSchedulingFeasible (2, [[1, 1], [1, 1]], 2) := by
  refine ⟨![![0, 1], ![1, 0]], by decide, by unfold taskLength; decide, fun j p q hpq => ?_,
    by unfold taskLength; decide⟩
  apply ico_disjoint
  fin_cases j <;> fin_cases p <;> fin_cases q <;> simp_all [taskLength]

/-- The decision problem accepts the two jobs with deadline `2`. -/
example : openShopSchedulingDec (bitEncode ((2, [[1, 1], [1, 1]], 2) :
    OpenShopSchedulingInstance)) = true := by
  have hw : NoWaitFlowShopScheduling.WellFormed ((2, [[1, 1], [1, 1]], 2) :
      OpenShopSchedulingInstance) := by
    unfold NoWaitFlowShopScheduling.WellFormed; decide
  simp [openShopSchedulingDec, bitDecode_bitEncode, hw, swap_feasible]

/-- With deadline `1` both unit tasks of a job would run in `[0, 1)`, which they may not share:
the well-formed instance is rejected. -/
example : NoWaitFlowShopScheduling.WellFormed ((2, [[1, 1]], 1) : OpenShopSchedulingInstance) ∧
    openShopSchedulingDec (bitEncode ((2, [[1, 1]], 1) : OpenShopSchedulingInstance)) =
      false := by
  have hf : ¬ OpenShopSchedulingFeasible (2, [[1, 1]], 1) := by
    rintro ⟨σ, -, -, hdis, hD⟩
    have e0 := hD 0 0
    have e1 := hD 1 0
    have hd := hdis 0 0 1 (by decide)
    simp [taskLength] at e0 e1 hd
    exact not_disjoint (x := 0) (by omega) (by omega) (by omega) (by omega) hd
  exact ⟨by unfold NoWaitFlowShopScheduling.WellFormed; decide,
    by simp [openShopSchedulingDec, bitDecode_bitEncode, hf]⟩

/-- A processor runs one task at a time: two unit tasks on processor `0` at times `0` and `0`
break the one-processor condition. -/
example : ¬ IsOpenShopSchedule (2, [[1, 1], [1, 1]], 2) ![![0, 0], ![1, 1]] := fun h =>
  absurd (h.1 0 (show ![![0, 0], ![1, 1]] 0 0 = ![![0, 0], ![1, 1]] 0 1 from rfl)) (by decide)

/-- A job listing one task on two processors is malformed; its missing task reads as length
`0`, so both tasks start at `0` and meet the deadline `1`. -/
example : OpenShopSchedulingFeasible (2, [[1]], 1) ∧
    ¬ NoWaitFlowShopScheduling.WellFormed ((2, [[1]], 1) : OpenShopSchedulingInstance) := by
  refine ⟨⟨![![0], ![0]], by decide, by unfold taskLength; decide, fun j p q hpq => ?_,
    by unfold taskLength; decide⟩, by unfold NoWaitFlowShopScheduling.WellFormed; decide⟩
  apply ico_disjoint
  fin_cases j; fin_cases p <;> fin_cases q <;> simp_all [taskLength]

/-- A lone continuation bit is a truncated instance encoding. -/
example : openShopSchedulingDec [true] = false := by
  have h : bitDecode (α := OpenShopSchedulingInstance) [true] = none := rfl
  simp [openShopSchedulingDec, h]

end MetaMathlibExt.Complexity.NPComplete.OpenShopScheduling
