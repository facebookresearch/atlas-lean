/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.StaffSchedulingDefs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.StaffScheduling

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

example (i : StaffSchedulingInstance) :
    staffSchedulingDec (bitEncode i) = true ↔ WellFormed i ∧ StaffSchedulingFeasible i := by
  simp [staffSchedulingDec, bitDecode_bitEncode]

/-- Two positions, two one-position tuples, one worker needed at each position; `n` workers. -/
private abbrev cover (n : ℕ) : StaffSchedulingInstance :=
  (2, 1, [[true, false], [false, true]], [1, 1], n)

/-- One worker on each tuple covers both positions with `2` workers. -/
private theorem cover_two_feasible : StaffSchedulingFeasible (cover 2) := by
  refine ⟨fun _ => 1, by decide, fun j hj => ?_⟩
  change j < 2 at hj
  interval_cases j <;> decide

/-- Each position is covered only by its own tuple, so one worker cannot cover both. -/
private theorem cover_one_infeasible : ¬ StaffSchedulingFeasible (cover 1) := by
  rintro ⟨f, hsum, hcov⟩
  have h0 := hcov 0 (by decide)
  have h1 := hcov 1 (by decide)
  change ∑ c : Fin 2, f c ≤ 1 at hsum
  change 1 ≤ ∑ c : Fin 2, f c * (if ([[true, false], [false, true]].get c).getD 0 false
    then 1 else 0) at h0
  change 1 ≤ ∑ c : Fin 2, f c * (if ([[true, false], [false, true]].get c).getD 1 false
    then 1 else 0) at h1
  rw [Fin.sum_univ_two] at hsum h0 h1
  change 1 ≤ f 0 * 1 + f 1 * 0 at h0
  change 1 ≤ f 0 * 0 + f 1 * 1 at h1
  omega

/-- The decision problem accepts the encoding of `cover 2`. -/
example : staffSchedulingDec (bitEncode (cover 2)) = true := by
  have hw : WellFormed (cover 2) := by unfold WellFormed; decide
  simp [staffSchedulingDec, bitDecode_bitEncode, hw, cover_two_feasible]

/-- It rejects the encoding of the well-formed instance `cover 1`. -/
example : WellFormed (cover 1) ∧ staffSchedulingDec (bitEncode (cover 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [staffSchedulingDec, bitDecode_bitEncode, cover_one_infeasible]

/-- Malformed: a tuple with two 1's where `k = 1`. It lets one worker cover both positions, so
the feasibility predicate alone accepts the instance. -/
example : StaffSchedulingFeasible ((2, 1, [[true, true]], [1, 1], 1) : StaffSchedulingInstance) ∧
    ¬ WellFormed ((2, 1, [[true, true]], [1, 1], 1) : StaffSchedulingInstance) ∧
    staffSchedulingDec
      (bitEncode ((2, 1, [[true, true]], [1, 1], 1) : StaffSchedulingInstance)) = false := by
  have hw : ¬ WellFormed ((2, 1, [[true, true]], [1, 1], 1) : StaffSchedulingInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => 1, by decide, fun j hj => ?_⟩, hw, ?_⟩
  · change j < 2 at hj
    interval_cases j <;> decide
  · simp [staffSchedulingDec, bitDecode_bitEncode, hw]

/-- Malformed: a tuple of the wrong length, `m = 0`, `k = 0`, `k > m`, or `R` of the wrong
length. -/
example : ¬ WellFormed ((2, 1, [[true]], [1, 1], 2) : StaffSchedulingInstance) ∧
    ¬ WellFormed ((0, 1, [], [], 2) : StaffSchedulingInstance) ∧
    ¬ WellFormed ((2, 0, [], [1, 1], 2) : StaffSchedulingInstance) ∧
    ¬ WellFormed ((1, 2, [], [1], 2) : StaffSchedulingInstance) ∧
    ¬ WellFormed ((2, 1, [], [1], 2) : StaffSchedulingInstance) := by
  unfold WellFormed; decide

/-- A missing requirement reads as `0` (`getD`): with `R` empty, no workers suffice. -/
example : StaffSchedulingFeasible ((2, 1, [], [], 0) : StaffSchedulingInstance) :=
  ⟨Fin.elim0, by simp, fun j _ => by simp⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : staffSchedulingDec [true] = false := by
  have h : bitDecode (α := StaffSchedulingInstance) [true] = none := rfl
  simp [staffSchedulingDec, h]

end MetaMathlibExt.Complexity.NPComplete.StaffScheduling
