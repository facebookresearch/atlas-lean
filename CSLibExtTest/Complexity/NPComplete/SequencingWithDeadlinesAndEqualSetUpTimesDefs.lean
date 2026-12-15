/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SequencingWithDeadlinesAndEqualSetUpTimesDefs
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndEqualSetUpTimes

open SequencingWithDeadlinesAndSetUpTimes
  (IsOneProcessorSchedule taskLength deadline compiler setUpTime)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : SequencingWithDeadlinesAndEqualSetUpTimesInstance) :
    sequencingWithDeadlinesAndEqualSetUpTimesDec (bitEncode i) = true ↔
      WellFormed i ∧ SequencingWithDeadlinesAndEqualSetUpTimesFeasible i := by
  simp [sequencingWithDeadlinesAndEqualSetUpTimesDec, bitDecode_bitEncode]

/-- Set-up times `a` and `b`; task `0` of compiler `0` due at `1`, task `1` of compiler `1` due
at `d`. -/
private abbrev two (a b d : ℕ) : SequencingWithDeadlinesAndEqualSetUpTimesInstance :=
  ([a, b], [(1, 1, 0), (1, d, 1)])

/-- Task `0` in `[0, 1)`, the set-up in `[1, 2)`, task `1` in `[2, 3)`. -/
private theorem two_three_feasible :
    SequencingWithDeadlinesAndEqualSetUpTimesFeasible (two 1 1 3) :=
  show SequencingWithDeadlinesAndSetUpTimes.SequencingWithDeadlinesAndSetUpTimesFeasible _ from
    ⟨![0, 2], by unfold IsOneProcessorSchedule taskLength; decide,
      by unfold taskLength deadline; decide, by unfold taskLength compiler setUpTime; decide⟩

/-- Task `0` must run in `[0, 1)`, so task `1`, due at `2`, has no room for the set-up. -/
private theorem two_two_infeasible :
    ¬ SequencingWithDeadlinesAndEqualSetUpTimesFeasible (two 1 1 2) := by
  rintro ⟨σ, ⟨hi, -⟩, hd, hs⟩
  have h0 : σ 0 + 1 ≤ 1 := hd 0
  have h1 : σ 1 + 1 ≤ 2 := hd 1
  have hne : σ 0 ≠ σ 1 := fun h => absurd (hi h) (by decide)
  have h := hs 0 1 (by omega) (fun t'' h => by omega)
    (by unfold compiler; decide)
  change σ 0 + 1 + 1 ≤ σ 1 at h
  omega

/-- The decision problem accepts the encoding of `two 1 1 3`. -/
example : sequencingWithDeadlinesAndEqualSetUpTimesDec (bitEncode (two 1 1 3)) = true := by
  have hw : WellFormed (two 1 1 3) := by
    unfold WellFormed SequencingWithDeadlinesAndSetUpTimes.WellFormed; decide
  simp [sequencingWithDeadlinesAndEqualSetUpTimesDec, bitDecode_bitEncode, hw,
    two_three_feasible]

/-- It rejects the encoding of the well-formed instance `two 1 1 2`. -/
example : WellFormed (two 1 1 2) ∧
    sequencingWithDeadlinesAndEqualSetUpTimesDec (bitEncode (two 1 1 2)) = false := by
  refine ⟨by unfold WellFormed SequencingWithDeadlinesAndSetUpTimes.WellFormed; decide, ?_⟩
  simp [sequencingWithDeadlinesAndEqualSetUpTimesDec, bitDecode_bitEncode, two_two_infeasible]

/-- Malformed: set-up times `1` and `2` differ. The instance is a well-formed and feasible
instance of the general problem (task `1` in `[3, 4)`), so only the equality rejects it. -/
example : SequencingWithDeadlinesAndSetUpTimes.WellFormed (two 1 2 4) ∧
    SequencingWithDeadlinesAndEqualSetUpTimesFeasible (two 1 2 4) ∧ ¬ WellFormed (two 1 2 4) ∧
    sequencingWithDeadlinesAndEqualSetUpTimesDec (bitEncode (two 1 2 4)) = false := by
  have hw : ¬ WellFormed (two 1 2 4) := by
    unfold WellFormed SequencingWithDeadlinesAndSetUpTimes.WellFormed; decide
  refine ⟨by unfold SequencingWithDeadlinesAndSetUpTimes.WellFormed; decide,
    (⟨![0, 3], by unfold IsOneProcessorSchedule taskLength; decide,
      by unfold taskLength deadline; decide,
      by unfold taskLength compiler setUpTime; decide⟩ :
        SequencingWithDeadlinesAndSetUpTimes.SequencingWithDeadlinesAndSetUpTimesFeasible _),
    hw, ?_⟩
  simp [sequencingWithDeadlinesAndEqualSetUpTimesDec, bitDecode_bitEncode, hw]

/-- Malformed: a base clause, a task of length `0`. -/
example :
    ¬ WellFormed (([1], [(0, 1, 0)]) : SequencingWithDeadlinesAndEqualSetUpTimesInstance) := by
  unfold WellFormed SequencingWithDeadlinesAndSetUpTimes.WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : sequencingWithDeadlinesAndEqualSetUpTimesDec [true] = false := by
  have h : bitDecode (α := SequencingWithDeadlinesAndEqualSetUpTimesInstance) [true] = none := rfl
  simp [sequencingWithDeadlinesAndEqualSetUpTimesDec, h]

end MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndEqualSetUpTimes
