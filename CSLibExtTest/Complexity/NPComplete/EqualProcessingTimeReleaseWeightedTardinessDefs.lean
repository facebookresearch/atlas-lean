/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.EqualProcessingTimeReleaseWeightedTardinessDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.EqualProcessingTimeReleaseWeightedTardiness

open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Processing time `2`, two jobs released at `0`, due at `2`, of weight `1`; bound `K`. -/
private abbrev twoJobs (K : ℕ) : EqualProcessingTimeReleaseWeightedTardinessInstance :=
  (2, [(0, 2, 1), (0, 2, 1)], K)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : EqualProcessingTimeReleaseWeightedTardinessInstance) :
    equalProcessingTimeReleaseWeightedTardinessDec (bitEncode i) = true ↔
      WellFormed i ∧ EqualProcessingTimeReleaseWeightedTardinessFeasible i := by
  simp [equalProcessingTimeReleaseWeightedTardinessDec, bitDecode_bitEncode]

/-- The accessors read release date, due date and weight. -/
example : release (2, [(3, 4, 5)], 0) ⟨0, by decide⟩ = 3 ∧
    dueDate (2, [(3, 4, 5)], 0) ⟨0, by decide⟩ = 4 ∧
    weight (2, [(3, 4, 5)], 0) ⟨0, by decide⟩ = 5 := ⟨rfl, rfl, rfl⟩

/-- Jobs at times `0` and `2`: only the second is late, by `2`. -/
private theorem twoJobs_two_feasible :
    EqualProcessingTimeReleaseWeightedTardinessFeasible (twoJobs 2) :=
  ⟨fun j => 2 * j.1, by unfold IsOneProcessorSchedule; decide, by decide, by decide⟩

/-- The jobs cannot share a start time and each runs `2` units, so one starts at `2` or later
and is late by at least `2`. -/
private theorem twoJobs_one_infeasible :
    ¬ EqualProcessingTimeReleaseWeightedTardinessFeasible (twoJobs 1) := by
  rintro ⟨s, ⟨hinj, hgap⟩, -, hsum⟩
  change ∑ j : Fin 2, weight (twoJobs 1) j * (s j + 2 - dueDate (twoJobs 1) j) ≤ 1 at hsum
  rw [Fin.sum_univ_two] at hsum
  change 1 * (s 0 + 2 - 2) + 1 * (s 1 + 2 - 2) ≤ 1 at hsum
  have hne : s 0 ≠ s 1 := fun h => absurd (hinj h) (by decide)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := hgap 1 0 h; dsimp only at this; omega
  · have := hgap 0 1 h; dsimp only at this; omega

/-- A job cannot start before its release date: released at `1` and due at `2`, a job of
processing time `2` is late by `1`. -/
example : ¬ EqualProcessingTimeReleaseWeightedTardinessFeasible (2, [(1, 2, 1)], 0) := by
  rintro ⟨s, -, hr, hsum⟩
  have r := hr ⟨0, by decide⟩
  change ∑ j : Fin 1, weight (2, [(1, 2, 1)], 0) j *
    (s j + 2 - dueDate (2, [(1, 2, 1)], 0) j) ≤ 0 at hsum
  rw [Fin.sum_univ_one] at hsum
  change 1 * (s 0 + 2 - 2) ≤ 0 at hsum
  change 1 ≤ s 0 at r
  omega

/-- The decision problem accepts the encoding of `twoJobs 2`. -/
example : equalProcessingTimeReleaseWeightedTardinessDec (bitEncode (twoJobs 2)) = true := by
  have hw : WellFormed (twoJobs 2) := by unfold WellFormed; decide
  simp [equalProcessingTimeReleaseWeightedTardinessDec, bitDecode_bitEncode, hw,
    twoJobs_two_feasible]

/-- It rejects the encoding of the well-formed instance `twoJobs 1`. -/
example : WellFormed (twoJobs 1) ∧
    equalProcessingTimeReleaseWeightedTardinessDec (bitEncode (twoJobs 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [equalProcessingTimeReleaseWeightedTardinessDec, bitDecode_bitEncode,
    twoJobs_one_infeasible]

/-- Malformed but feasible: processing time `0` makes every job on time, yet `p` must be
positive, and the decision problem rejects the instance only through `WellFormed`. -/
example : EqualProcessingTimeReleaseWeightedTardinessFeasible (0, [(0, 0, 1)], 0) ∧
    equalProcessingTimeReleaseWeightedTardinessDec
      (bitEncode ((0, [(0, 0, 1)], 0) : EqualProcessingTimeReleaseWeightedTardinessInstance)) =
        false := by
  have hw : ¬ WellFormed
      ((0, [(0, 0, 1)], 0) : EqualProcessingTimeReleaseWeightedTardinessInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => 0, by unfold IsOneProcessorSchedule; decide, by decide, by decide⟩, ?_⟩
  simp [equalProcessingTimeReleaseWeightedTardinessDec, bitDecode_bitEncode, hw]

/-- Malformed: a job of weight `0`. -/
example :
    ¬ WellFormed ((1, [(0, 1, 0)], 5) : EqualProcessingTimeReleaseWeightedTardinessInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : equalProcessingTimeReleaseWeightedTardinessDec [true] = false := by
  have h : bitDecode (α := EqualProcessingTimeReleaseWeightedTardinessInstance) [true] = none :=
    rfl
  simp [equalProcessingTimeReleaseWeightedTardinessDec, h]

end MetaMathlibExt.Complexity.NPComplete.EqualProcessingTimeReleaseWeightedTardiness
