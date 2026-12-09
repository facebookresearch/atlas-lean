/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TotalLateWorkDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.TotalLateWork

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

example (i : TotalLateWorkInstance) :
    totalLateWorkDec (bitEncode i) = true ↔ TotalLateWorkFeasible i := by
  simp [totalLateWorkDec, bitDecode_bitEncode]

open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)

/-- Two jobs of length `2`, both due at `2`; bound `K`. -/
private abbrev twin (K : ℕ) : TotalLateWorkInstance := ([(2, 2), (2, 2)], K)

/-- Running the jobs on `[0, 2)` and `[2, 4)`: the second is entirely late, late work `2`. -/
private theorem twin_two_feasible : TotalLateWorkFeasible (twin 2) :=
  ⟨fun j => 2 * j, by unfold IsOneProcessorSchedule; decide, by decide⟩

/-- Whichever job runs second completes at `4` or later, so all of it is late. -/
private theorem twin_one_infeasible : ¬ TotalLateWorkFeasible (twin 1) := by
  rintro ⟨σ, ⟨hinj, hord⟩, hsum⟩
  change ∑ j : Fin 2, lateWork (twin 1) j (σ j + processingTime (twin 1) j) ≤ 1 at hsum
  rw [Fin.sum_univ_two] at hsum
  change min 2 (σ 0 + 2 - 2) + min 2 (σ 1 + 2 - 2) ≤ 1 at hsum
  have hne : σ 0 ≠ σ 1 := fun h => absurd (hinj h) (by decide)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have h' : σ 0 + 2 ≤ σ 1 := hord 1 0 h
    omega
  · have h' : σ 1 + 2 ≤ σ 0 := hord 0 1 h
    omega

/-- The decision problem accepts the encoding of `twin 2`. -/
example : totalLateWorkDec (bitEncode (twin 2)) = true := by
  simp [totalLateWorkDec, bitDecode_bitEncode, twin_two_feasible]

/-- It rejects the encoding of `twin 1`. -/
example : totalLateWorkDec (bitEncode (twin 1)) = false := by
  simp [totalLateWorkDec, bitDecode_bitEncode, twin_one_infeasible]

/-- Late work is capped at the processing time: a job of length `1` due at `0` that completes
at `6` has late work `1`, not `6`. -/
example : lateWork ([(1, 0)], 0) ⟨0, by decide⟩ 6 = 1 := by decide

/-- An early job has late work `0` (natural-number subtraction). -/
example : lateWork ([(3, 5)], 0) ⟨0, by decide⟩ 4 = 0 := by decide

/-- A partly late job counts only its late part: length `3`, due at `5`, completing at `7`. -/
example : lateWork ([(3, 5)], 0) ⟨0, by decide⟩ 7 = 2 := by decide

/-- There is no well-formedness condition: the instance with no jobs and bound `0` is
accepted. -/
example : totalLateWorkDec (bitEncode (([], 0) : TotalLateWorkInstance)) = true := by
  have hf : TotalLateWorkFeasible ([], 0) :=
    ⟨Fin.elim0, ⟨fun a => a.elim0, fun a => a.elim0⟩, by simp⟩
  simp [totalLateWorkDec, bitDecode_bitEncode, hf]

/-- A lone continuation bit is a truncated instance encoding. -/
example : totalLateWorkDec [true] = false := by
  have h : bitDecode (α := TotalLateWorkInstance) [true] = none := rfl
  simp [totalLateWorkDec, h]

end MetaMathlibExt.Complexity.NPComplete.TotalLateWork
