/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorOpenShopMeanFlowTimeDefs
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopMeanFlowTime

open OpenShopScheduling (OpenShopSchedulingInstance)
open NoWaitFlowShopScheduling (IsOpenShopSchedule taskLength)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : OpenShopSchedulingInstance) :
    twoProcessorOpenShopMeanFlowTimeDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoProcessorOpenShopMeanFlowTimeFeasible i := by
  simp [twoProcessorOpenShopMeanFlowTimeDec, bitDecode_bitEncode]

/-- The two tasks of job `j` occupy disjoint intervals. -/
private theorem job_disjoint (i : OpenShopSchedulingInstance) (σ : Fin i.1 → Fin i.2.1.length → ℕ)
    (h : IsOpenShopSchedule i σ) (j : Fin i.2.1.length) (p q : Fin i.1) (hpq : p ≠ q) :
    min (σ p j + taskLength i p j) (σ q j + taskLength i q j) ≤ max (σ p j) (σ q j) :=
  Set.Ico_disjoint_Ico.mp (h.2.2.1 j p q hpq)

/-- `n` jobs of two unit tasks on two processors, total-completion bound `K`. -/
private abbrev unit (n K : ℕ) : OpenShopSchedulingInstance := (2, List.replicate n [1, 1], K)

/-- One job runs on `[0, 1)` and `[1, 2)`: completion `2`. -/
private theorem one_two : TwoProcessorOpenShopMeanFlowTimeFeasible (unit 1 2) := by
  refine ⟨fun p _ => p.1, ?_, by unfold taskLength; decide⟩
  simp only [IsOpenShopSchedule, Set.Ico_disjoint_Ico, Function.Injective]
  unfold taskLength
  decide

/-- The job's tasks are disjoint, so the later one ends at `2` or later. -/
private theorem one_one : ¬ TwoProcessorOpenShopMeanFlowTimeFeasible (unit 1 1) := by
  rintro ⟨σ, h, hK⟩
  have d := job_disjoint _ σ h ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have s := fun q => (Finset.le_sup (f := fun r => σ r ⟨0, by decide⟩ + taskLength (unit 1 1) r
    ⟨0, by decide⟩) (Finset.mem_univ q)).trans ((Finset.single_le_sum
      (f := fun j => Finset.univ.sup fun r => σ r j + taskLength (unit 1 1) r j)
      (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (⟨0, by decide⟩ : Fin (unit 1 1).2.1.length))).trans hK)
  have s0 := s ⟨0, by decide⟩
  have s1 := s ⟨1, by decide⟩
  change min (σ _ _ + 1) (σ _ _ + 1) ≤ max (σ _ _) (σ _ _) at d
  change σ _ _ + 1 ≤ 1 at s0 s1
  omega

/-- The decision problem accepts the encoding of `unit 1 2`. -/
example : twoProcessorOpenShopMeanFlowTimeDec (bitEncode (unit 1 2)) = true := by
  have hw : WellFormed (unit 1 2) := by unfold WellFormed; decide
  simp [twoProcessorOpenShopMeanFlowTimeDec, bitDecode_bitEncode, hw, one_two]

/-- It rejects the encoding of the well-formed instance `unit 1 1`. -/
example : WellFormed (unit 1 1) ∧
    twoProcessorOpenShopMeanFlowTimeDec (bitEncode (unit 1 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [twoProcessorOpenShopMeanFlowTimeDec, bitDecode_bitEncode, one_one]

/-- Malformed: no jobs, whose total completion `0` meets the bound `0`. -/
example : TwoProcessorOpenShopMeanFlowTimeFeasible (unit 0 0) ∧ ¬ WellFormed (unit 0 0) := by
  refine ⟨⟨fun _ _ => 0, ?_, by decide⟩, by unfold WellFormed; decide⟩
  simp only [IsOpenShopSchedule, Set.Ico_disjoint_Ico, Function.Injective]
  decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorOpenShopMeanFlowTimeDec [true] = false := by
  have h : bitDecode (α := OpenShopSchedulingInstance) [true] = none := rfl
  simp [twoProcessorOpenShopMeanFlowTimeDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorOpenShopMeanFlowTime
