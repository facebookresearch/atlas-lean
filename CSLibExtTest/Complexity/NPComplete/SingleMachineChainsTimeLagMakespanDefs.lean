/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SingleMachineChainsTimeLagMakespanDefs

namespace MetaMathlibExt.Complexity.NPComplete.SingleMachineChainsTimeLagMakespan

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : SingleMachineChainsTimeLagMakespanInstance) :
    singleMachineChainsTimeLagMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ SingleMachineChainsTimeLagMakespanFeasible i := by
  simp [singleMachineChainsTimeLagMakespanDec, bitDecode_bitEncode]

/-- Two unit jobs in the chain `0 → 1` with time lag `1`, and the bound `K`. -/
private abbrev chain (K : ℕ) : SingleMachineChainsTimeLagMakespanInstance :=
  ([1, 1], [[0, 1]], 1, K)

/-- Job `0` in `[0, 1)`, the lag `[1, 2)`, job `1` in `[2, 3)`. -/
private theorem chain_three_feasible : SingleMachineChainsTimeLagMakespanFeasible (chain 3) := by
  refine ⟨fun j => 2 * j, by unfold pt; decide, by unfold pt; decide, ?_⟩
  intro c hc k hk
  rcases List.mem_singleton.mp hc with rfl
  have hk0 : k = 0 := by simp at hk; omega
  subst hk0
  unfold pt; decide

/-- Job `1` starts at least `2` after job `0` starts, so it completes at `3` or later. -/
private theorem chain_two_infeasible : ¬ SingleMachineChainsTimeLagMakespanFeasible (chain 2) := by
  rintro ⟨S, hK, -, hc⟩
  have h01 : S 0 + 1 + 1 ≤ S 1 := hc [0, 1] (by simp) 0 (by decide)
  have h1 : S 1 + 1 ≤ 2 := hK 1 (by decide)
  omega

/-- The decision problem accepts the encoding of `chain 3`. -/
example : singleMachineChainsTimeLagMakespanDec (bitEncode (chain 3)) = true := by
  have hw : WellFormed (chain 3) := by unfold WellFormed; decide
  simp [singleMachineChainsTimeLagMakespanDec, bitDecode_bitEncode, hw, chain_three_feasible]

/-- It rejects the encoding of the well-formed instance `chain 2`. -/
example : WellFormed (chain 2) ∧
    singleMachineChainsTimeLagMakespanDec (bitEncode (chain 2)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [singleMachineChainsTimeLagMakespanDec, bitDecode_bitEncode, chain_two_infeasible]

/-- Two jobs may not overlap on the machine. -/
example : ¬ SingleMachineChainsTimeLagMakespanFeasible ([1, 1], [], 0, 1) := by
  rintro ⟨S, hK, hd, -⟩
  have h0 : S 0 + 1 ≤ 1 := hK 0 (by decide)
  have h1 : S 1 + 1 ≤ 1 := hK 1 (by decide)
  have h := hd 0 (by decide) 1 (by decide) (by decide)
  change S 0 + 1 ≤ S 1 ∨ S 1 + 1 ≤ S 0 at h
  omega

/-- Malformed: the chain names job `5`, which does not exist. Its processing time reads as `0`
(`getD`) and the deadline and overlap conditions cover only jobs, so the feasibility predicate
alone accepts the instance. -/
example : SingleMachineChainsTimeLagMakespanFeasible ([1], [[0, 5]], 0, 1) ∧
    ¬ WellFormed (([1], [[0, 5]], 0, 1) : SingleMachineChainsTimeLagMakespanInstance) ∧
    singleMachineChainsTimeLagMakespanDec
      (bitEncode (([1], [[0, 5]], 0, 1) : SingleMachineChainsTimeLagMakespanInstance)) = false := by
  have hw : ¬ WellFormed (([1], [[0, 5]], 0, 1) : SingleMachineChainsTimeLagMakespanInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun j => j, by unfold pt; decide, by unfold pt; decide, ?_⟩, hw, ?_⟩
  · intro c hc k hk
    rcases List.mem_singleton.mp hc with rfl
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    unfold pt; decide
  · simp [singleMachineChainsTimeLagMakespanDec, bitDecode_bitEncode, hw]

/-- Malformed: job `1` lies in two chains. -/
example :
    ¬ WellFormed (([1, 1], [[0, 1], [1]], 0, 9) : SingleMachineChainsTimeLagMakespanInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : singleMachineChainsTimeLagMakespanDec [true] = false := by
  have h : bitDecode (α := SingleMachineChainsTimeLagMakespanInstance) [true] = none := rfl
  simp [singleMachineChainsTimeLagMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.SingleMachineChainsTimeLagMakespan
