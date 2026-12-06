/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobsTotalCompletionDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobsTotalCompletion

open MultiPurposeJobShopThreeJobs (MPMJobShopInstance Operation opLength IsMPMJobShopSchedule
  MPMWellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Three machines, three one-operation unit jobs, job `j` eligible for machine `j + 1` only;
total-completion bound `K`. -/
private abbrev spread (K : ℕ) : MPMJobShopInstance :=
  (3, [[(1, [1])], [(1, [2])], [(1, [3])]], K)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MPMJobShopInstance) :
    multiPurposeJobShopThreeJobsTotalCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ MultiPurposeJobShopThreeJobsTotalCompletionFeasible i := by
  simp [multiPurposeJobShopThreeJobsTotalCompletionDec, bitDecode_bitEncode]

/-- Each job on its own machine at time `0`: completions `1 + 1 + 1 = 3`. -/
private theorem spread_feasible :
    MultiPurposeJobShopThreeJobsTotalCompletionFeasible (spread 3) :=
  ⟨fun t => t.1.1 + 1, fun _ => 0, ⟨by decide, by decide, by decide⟩, fun _ => 1, by decide,
    by decide⟩

/-- Every job completes at `1` or later, so the total is at least `3`. -/
private theorem spread_infeasible :
    ¬ MultiPurposeJobShopThreeJobsTotalCompletionFeasible (spread 2) := by
  rintro ⟨a, σ, -, C, hC, hsum⟩
  have c : ∀ j, 1 ≤ C j := fun j => by
    rw [hC j ⟨0, by fin_cases j <;> decide⟩ (by fin_cases j <;> rfl)]
    have : opLength (spread 2) ⟨j, ⟨0, by fin_cases j <;> decide⟩⟩ = 1 := by fin_cases j <;> rfl
    omega
  change ∑ j : Fin 3, C j ≤ 2 at hsum
  rw [Fin.sum_univ_three] at hsum
  have := c 0
  have := c 1
  have := c 2
  omega

/-- One machine cannot run two operations of positive length at once. -/
example :
    ¬ IsMPMJobShopSchedule ((3, [[(1, [1])], [(1, [1])], [(1, [1])]], 9) : MPMJobShopInstance)
      (fun _ => 1) (fun _ => 0) := by
  unfold IsMPMJobShopSchedule opLength; decide

/-- An operation of length `0` occupies no machine time, and the operations of one job run in
order. -/
example : IsMPMJobShopSchedule ((3, [[(0, [1]), (1, [1])], [(1, [1])], [(0, [1])]], 9) :
      MPMJobShopInstance) (fun _ => 1) (fun t => if t.1.1 = 1 then 1 else 0) ∧
    ¬ IsMPMJobShopSchedule ((3, [[(1, [1]), (1, [2])], [(1, [3])], [(1, [3])]], 9) :
      MPMJobShopInstance) (fun t => t.2.1 + 1) (fun t => if t.1.1 = 2 then 1 else 0) := by
  constructor <;> unfold IsMPMJobShopSchedule opLength MultiPurposeJobShopThreeJobs.eligible <;>
    decide

/-- Three machines take the place of the parent's two: machine `3` is eligible here, but not in
the two-machine model. -/
example : WellFormed (spread 3) ∧ ¬ MultiPurposeJobShopThreeJobs.WellFormed (spread 3) := by
  constructor
  · unfold WellFormed MPMWellFormed; decide
  · unfold MultiPurposeJobShopThreeJobs.WellFormed MPMWellFormed; decide

/-- The decision problem accepts the encoding of `spread 3`. -/
example : multiPurposeJobShopThreeJobsTotalCompletionDec (bitEncode (spread 3)) = true := by
  have hw : WellFormed (spread 3) := by unfold WellFormed MPMWellFormed; decide
  simp [multiPurposeJobShopThreeJobsTotalCompletionDec, bitDecode_bitEncode, hw,
    spread_feasible]

/-- It rejects the encoding of the well-formed instance `spread 2`. -/
example : WellFormed (spread 2) ∧
    multiPurposeJobShopThreeJobsTotalCompletionDec (bitEncode (spread 2)) = false := by
  refine ⟨by unfold WellFormed MPMWellFormed; decide, ?_⟩
  simp [multiPurposeJobShopThreeJobsTotalCompletionDec, bitDecode_bitEncode, spread_infeasible]

/-- Malformed but feasible: two jobs instead of three, scheduled with total `2`; the decision
problem rejects the instance only through `WellFormed`. -/
example :
    MultiPurposeJobShopThreeJobsTotalCompletionFeasible (3, [[(1, [1])], [(1, [2])]], 2) ∧
    multiPurposeJobShopThreeJobsTotalCompletionDec
      (bitEncode ((3, [[(1, [1])], [(1, [2])]], 2) : MPMJobShopInstance)) = false := by
  have hw : ¬ WellFormed ((3, [[(1, [1])], [(1, [2])]], 2) : MPMJobShopInstance) :=
    fun h => absurd h.2 (by decide)
  refine ⟨⟨fun t => t.1.1 + 1, fun _ => 0, ⟨by decide, by decide, by decide⟩, fun _ => 1,
    by decide, by decide⟩, ?_⟩
  simp [multiPurposeJobShopThreeJobsTotalCompletionDec, bitDecode_bitEncode, hw]

/-- Malformed: an empty job, an operation without eligible machines, or machine `4`. -/
example : ¬ WellFormed ((3, [[], [(1, [2])], [(1, [3])]], 9) : MPMJobShopInstance) ∧
    ¬ WellFormed ((3, [[(1, [])], [(1, [2])], [(1, [3])]], 9) : MPMJobShopInstance) ∧
    ¬ WellFormed ((3, [[(1, [4])], [(1, [2])], [(1, [3])]], 9) : MPMJobShopInstance) := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold WellFormed MPMWellFormed <;> decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : multiPurposeJobShopThreeJobsTotalCompletionDec [true] = false := by
  have h : bitDecode (α := MPMJobShopInstance) [true] = none := rfl
  simp [multiPurposeJobShopThreeJobsTotalCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobsTotalCompletion
