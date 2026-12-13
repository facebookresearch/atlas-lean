/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PrecedenceTimeLagMakespanDefs
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceTimeLagMakespan

open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : PrecedenceTimeLagMakespanInstance) :
    precedenceTimeLagMakespanDec (bitEncode i) = true ↔
      WellFormed i ∧ PrecedenceTimeLagMakespanFeasible i := by
  simp [precedenceTimeLagMakespanDec, bitDecode_bitEncode]

/-- Two unit jobs `0 → 1`, time lag `l`, makespan bound `K`. -/
private abbrev chain (l K : ℕ) : PrecedenceTimeLagMakespanInstance := ([1, 1], [(0, 1)], l, K)

private theorem chain_wellFormed (l K : ℕ) : WellFormed (chain l K) := by
  refine ⟨by simp, by simp, { irrefl := fun a h => ?_, trans := fun a b c h1 h2 => ?_ }⟩
  · simp [Prec] at h; omega
  · simp [Prec] at h1 h2; omega

/-- Job `1` waits the lag `1` after job `0` and completes at `3`. -/
private theorem lag_three : PrecedenceTimeLagMakespanFeasible (chain 1 3) :=
  ⟨![0, 2], by unfold IsOneProcessorSchedule Function.Injective; decide,
    by unfold Prec; decide, by decide⟩

/-- With lag `1`, job `1` cannot complete by `2`. -/
private theorem lag_two : ¬ PrecedenceTimeLagMakespanFeasible (chain 1 2) := by
  rintro ⟨σ, -, hl, hK⟩
  have h := hl ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp [Prec])
  have h1 := hK ⟨1, by decide⟩
  change σ _ + 1 + 1 ≤ σ _ at h
  change σ _ + 1 ≤ 2 at h1
  omega

/-- Without a lag, the jobs run back to back within `2`. -/
example : PrecedenceTimeLagMakespanFeasible (chain 0 2) :=
  ⟨![0, 1], by unfold IsOneProcessorSchedule Function.Injective; decide,
    by unfold Prec; decide, by decide⟩

/-- The decision problem accepts the encoding of `chain 1 3`. -/
example : precedenceTimeLagMakespanDec (bitEncode (chain 1 3)) = true := by
  simp [precedenceTimeLagMakespanDec, bitDecode_bitEncode, chain_wellFormed, lag_three]

/-- It rejects the encoding of the well-formed instance `chain 1 2`. -/
example : WellFormed (chain 1 2) ∧ precedenceTimeLagMakespanDec (bitEncode (chain 1 2)) = false :=
  ⟨chain_wellFormed 1 2, by simp [precedenceTimeLagMakespanDec, bitDecode_bitEncode, lag_two]⟩

/-- Malformed: a job of processing time `2`, which the unit-time schedule ignores, so the
instance is feasible. -/
example : PrecedenceTimeLagMakespanFeasible ([2], [], 0, 1) ∧
    ¬ WellFormed (([2], [], 0, 1) : PrecedenceTimeLagMakespanInstance) :=
  ⟨⟨![0], by unfold IsOneProcessorSchedule Function.Injective; decide, by unfold Prec; decide,
    by decide⟩, fun h => absurd (h.1 2 (by simp)) (by decide)⟩

/-- Malformed: the listed pairs `0 → 1` and `1 → 2` without `0 → 2` are not transitive. -/
example : ¬ WellFormed (([1, 1, 1], [(0, 1), (1, 2)], 0, 3) : PrecedenceTimeLagMakespanInstance) :=
  fun h => absurd (h.2.2.trans ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by simp [Prec])
    (by simp [Prec])) (by simp [Prec])

/-- A lone continuation bit is a truncated instance encoding. -/
example : precedenceTimeLagMakespanDec [true] = false := by
  have h : bitDecode (α := PrecedenceTimeLagMakespanInstance) [true] = none := rfl
  simp [precedenceTimeLagMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.PrecedenceTimeLagMakespan
