/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShopTotalCompletionDefs
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShopTotalCompletion

open MetaMathlibExt.Complexity.NPComplete.OpenShopScheduling (OpenShopSchedulingInstance)
open MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopScheduling
  (IsOpenShopSchedule taskLength)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : OpenShopSchedulingInstance) :
    twoProcessorNoWaitOpenShopTotalCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoProcessorNoWaitOpenShopTotalCompletionFeasible i := by
  simp [twoProcessorNoWaitOpenShopTotalCompletionDec, bitDecode_bitEncode]

/-- The two tasks of job `j` occupy disjoint intervals. -/
private theorem job_disjoint (i : OpenShopSchedulingInstance) (σ : Fin i.1 → Fin i.2.1.length → ℕ)
    (h : IsOpenShopSchedule i σ) (j : Fin i.2.1.length) (p q : Fin i.1) (hpq : p ≠ q) :
    min (σ p j + taskLength i p j) (σ q j + taskLength i q j) ≤ max (σ p j) (σ q j) :=
  Set.Ico_disjoint_Ico.mp (h.2.2.1 j p q hpq)

/-- `n` jobs of two unit tasks on two processors, total-completion bound `K`. -/
private abbrev unit (n K : ℕ) : OpenShopSchedulingInstance := (2, List.replicate n [1, 1], K)

/-- One job runs on processor `0` at `0` and on processor `1` at `1`: completion `2`. -/
private theorem one_two : TwoProcessorNoWaitOpenShopTotalCompletionFeasible (unit 1 2) := by
  refine ⟨fun p _ => p.1, ?_, by unfold taskLength; decide, by unfold taskLength; decide⟩
  simp only [IsOpenShopSchedule, Set.Ico_disjoint_Ico, Function.Injective]
  unfold taskLength
  decide

/-- The second task of a job ends two units after the first starts, so the completion time is
at least `2`. -/
private theorem one_one : ¬ TwoProcessorNoWaitOpenShopTotalCompletionFeasible (unit 1 1) := by
  rintro ⟨σ, -, hnw, hK⟩
  obtain ⟨p, q, -, hq⟩ := hnw ⟨0, by decide⟩
  have lp : taskLength (unit 1 1) p ⟨0, by decide⟩ = 1 := by fin_cases p <;> rfl
  have lq : taskLength (unit 1 1) q ⟨0, by decide⟩ = 1 := by fin_cases q <;> rfl
  have hs := (Finset.le_sup (f := fun r => σ r ⟨0, by decide⟩ + taskLength (unit 1 1) r
    ⟨0, by decide⟩) (Finset.mem_univ q)).trans (Finset.single_le_sum
      (f := fun j => Finset.univ.sup fun r => σ r j + taskLength (unit 1 1) r j)
      (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (⟨0, by decide⟩ : Fin (unit 1 1).2.1.length)))
  have := hs.trans hK
  simp only [lp, lq] at hq this
  change σ q _ + 1 ≤ 1 at this
  omega

/-- The decision problem accepts the encoding of `unit 1 2`. -/
example : twoProcessorNoWaitOpenShopTotalCompletionDec (bitEncode (unit 1 2)) = true := by
  have hw : WellFormed (unit 1 2) := by unfold WellFormed; decide
  simp [twoProcessorNoWaitOpenShopTotalCompletionDec, bitDecode_bitEncode, hw, one_two]

/-- It rejects the encoding of the well-formed instance `unit 1 1`. -/
example : WellFormed (unit 1 1) ∧
    twoProcessorNoWaitOpenShopTotalCompletionDec (bitEncode (unit 1 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [twoProcessorNoWaitOpenShopTotalCompletionDec, bitDecode_bitEncode, one_one]

/-- Malformed: a job of one task, whose missing task reads as length `0`; the instance is
feasible. -/
example : TwoProcessorNoWaitOpenShopTotalCompletionFeasible ((2, [[1]], 1) :
      OpenShopSchedulingInstance) ∧
    ¬ WellFormed ((2, [[1]], 1) : OpenShopSchedulingInstance) := by
  refine ⟨⟨fun _ _ => 0, ?_, by unfold taskLength; decide, by unfold taskLength; decide⟩,
    by unfold WellFormed; decide⟩
  simp only [IsOpenShopSchedule, Set.Ico_disjoint_Ico, Function.Injective]
  unfold taskLength
  decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorNoWaitOpenShopTotalCompletionDec [true] = false := by
  have h : bitDecode (α := OpenShopSchedulingInstance) [true] = none := rfl
  simp [twoProcessorNoWaitOpenShopTotalCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShopTotalCompletion
