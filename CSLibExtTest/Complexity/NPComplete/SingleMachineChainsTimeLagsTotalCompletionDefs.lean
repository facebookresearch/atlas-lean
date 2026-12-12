/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SingleMachineChainsTimeLagsTotalCompletionDefs
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.SingleMachineChainsTimeLagsTotalCompletion

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : SingleMachineChainsTimeLagsTotalCompletionInstance) :
    singleMachineChainsTimeLagsTotalCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ SingleMachineChainsTimeLagsTotalCompletionFeasible i := by
  simp [singleMachineChainsTimeLagsTotalCompletionDec, bitDecode_bitEncode]

/-- One chain of two unit jobs with time lag `1`, and the bound `K`. -/
private abbrev chain (K : ℕ) : SingleMachineChainsTimeLagsTotalCompletionInstance :=
  ([[1, 1]], 1, K)

/-- The jobs of the chain start at `0` and `2`, completing at `1` and `3`. -/
private theorem chain_four_feasible :
    SingleMachineChainsTimeLagsTotalCompletionFeasible (chain 4) := by
  refine ⟨fun _ k => 2 * k, ?_, ?_, by unfold chainLength ptime; decide⟩
  · intro c hc k hk
    have hc0 : c = 0 := by simp at hc; omega
    subst hc0
    simp [chainLength] at hk
    unfold chainLength ptime
    interval_cases k <;> decide
  intro c hc k hk
  have hc0 : c = 0 := by simp at hc; omega
  subst hc0
  have hk0 : k = 0 := by simp [chainLength] at hk; omega
  subst hk0
  unfold ptime; decide

/-- The second job starts at least `2` after the first, so the completion times sum to `4` or
more. -/
private theorem chain_three_infeasible :
    ¬ SingleMachineChainsTimeLagsTotalCompletionFeasible (chain 3) := by
  rintro ⟨S, -, hl, hs⟩
  have h01 : S 0 0 + 1 + 1 ≤ S 0 1 := hl 0 (by decide) 0 (by decide)
  simp [Finset.sum_range_succ, chainLength, ptime] at hs
  omega

/-- The decision problem accepts the encoding of `chain 4`. -/
example : singleMachineChainsTimeLagsTotalCompletionDec (bitEncode (chain 4)) = true := by
  have hw : WellFormed (chain 4) := by unfold WellFormed; decide
  simp [singleMachineChainsTimeLagsTotalCompletionDec, bitDecode_bitEncode, hw,
    chain_four_feasible]

/-- It rejects the encoding of the well-formed instance `chain 3`. -/
example : WellFormed (chain 3) ∧
    singleMachineChainsTimeLagsTotalCompletionDec (bitEncode (chain 3)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [singleMachineChainsTimeLagsTotalCompletionDec, bitDecode_bitEncode,
    chain_three_infeasible]

/-- Another chain's job may run during the lag: chain `0` at `0` and `2`, chain `1` at `1`. -/
example : SingleMachineChainsTimeLagsTotalCompletionFeasible ([[1, 1], [1]], 1, 6) := by
  refine ⟨fun c k => if c = 0 then 2 * k else 1, ?_, ?_, by unfold chainLength ptime; decide⟩
  · intro c hc k hk
    simp at hc
    unfold chainLength ptime at *
    interval_cases c
    · have : k < 2 := by simpa using hk
      interval_cases k <;> decide
    · have : k < 1 := by simpa using hk
      interval_cases k
      decide
  intro c hc k hk
  have hc0 : c = 0 := by
    rcases Nat.lt_or_ge c 1 with h | h
    · omega
    · have : c = 1 := by simp at hc; omega
      subst this; simp [chainLength] at hk
  subst hc0
  have hk0 : k = 0 := by simp [chainLength] at hk; omega
  subst hk0
  unfold ptime; decide

/-- Malformed: an empty chain. With no jobs the feasibility predicate holds with the bound
`0`. -/
example : SingleMachineChainsTimeLagsTotalCompletionFeasible ([[]], 0, 0) ∧
    ¬ WellFormed (([[]], 0, 0) : SingleMachineChainsTimeLagsTotalCompletionInstance) ∧
    singleMachineChainsTimeLagsTotalCompletionDec
      (bitEncode (([[]], 0, 0) : SingleMachineChainsTimeLagsTotalCompletionInstance)) = false := by
  have hw : ¬ WellFormed (([[]], 0, 0) : SingleMachineChainsTimeLagsTotalCompletionInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ _ => 0, ?_, ?_, by unfold chainLength ptime; decide⟩, hw, ?_⟩
  · intro c hc k hk
    have hc0 : c = 0 := by simp at hc; omega
    subst hc0
    simp [chainLength] at hk
  · intro c hc k hk
    have hc0 : c = 0 := by simp at hc; omega
    subst hc0
    simp [chainLength] at hk
  · simp [singleMachineChainsTimeLagsTotalCompletionDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : singleMachineChainsTimeLagsTotalCompletionDec [true] = false := by
  have h : bitDecode (α := SingleMachineChainsTimeLagsTotalCompletionInstance) [true] = none := rfl
  simp [singleMachineChainsTimeLagsTotalCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.SingleMachineChainsTimeLagsTotalCompletion
