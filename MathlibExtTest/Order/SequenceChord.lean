/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.SequenceChord
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Tests for a finite sequence and the chord through its endpoints

* The convex sequence `0, 1, 3, 6` on `{0, 1, 2, 3}` lies strictly below the chord through
  `(0, 0)` and `(3, 6)` at the interior indices, and the concave sequence `0, 3, 5, 6` lies
  strictly above it.
* The valley `0, 1, 1, 1, 4`, whose increments `1, 0, 0, 3` first do not increase and then
  increase, crosses the chord through `(0, 0)` and `(4, 4)` once, downwards: it is at the chord
  at the index `1` and at or below it at every later index below `4`, and strictly below it from
  the index `2` on.
* The hill `0, 3, 4, 4`, whose increments `3, 1, 0` do not increase, stays above the chord
  through `(0, 0)` and `(3, 4)` once it is: it is strictly above the chord at the index `1`,
  hence at the index `2` as well. It never crosses the chord downwards.
-/

namespace MathlibExtTest.Order.SequenceChord

open MathlibExt.Order.SequenceChord
open MathlibExt.Combinatorics.Sequences.Unimodal

-- The convex sequence `0, 1, 3, 6`.
private def convexSeq : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | _ => 6

-- The concave sequence `0, 3, 5, 6`.
private def concaveSeq : ℕ → ℝ
  | 0 => 0
  | 1 => 3
  | 2 => 5
  | _ => 6

-- The valley sequence `0, 1, 1, 1, 4`, with increments `1, 0, 0, 3`.
private def valleySeq : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | _ => 4

-- The hill sequence `0, 3, 4, 4`, with increments `3, 1, 0`.
private def hillSeq : ℕ → ℝ
  | 0 => 0
  | 1 => 3
  | 2 => 4
  | _ => 4

private theorem convexSeq_strictMonoOn :
    StrictMonoOn (fun k => convexSeq (k + 1) - convexSeq k) (Set.Iio 3) := by
  intro p hp q hq hpq
  have hp' : p < 3 := Set.mem_Iio.1 hp
  have hq' : q < 3 := Set.mem_Iio.1 hq
  interval_cases q <;> interval_cases p <;> norm_num [convexSeq]

/-- The convex sequence is strictly below the chord at both interior indices. -/
example : (3 : ℝ) * convexSeq 1 < 1 * convexSeq 3 ∧ (3 : ℝ) * convexSeq 2 < 2 * convexSeq 3 := by
  constructor
  · have := mul_lt_mul_of_increments_strictMonoOn (by norm_num [convexSeq])
      convexSeq_strictMonoOn (i := 1) (by norm_num) (by norm_num)
    norm_num at this ⊢
    linarith
  · have := mul_lt_mul_of_increments_strictMonoOn (by norm_num [convexSeq])
      convexSeq_strictMonoOn (i := 2) (by norm_num) (by norm_num)
    norm_num at this ⊢
    linarith

/-- A convex sequence is weakly below the chord at an interior index, and at the endpoints. -/
example : (3 : ℝ) * convexSeq 2 ≤ 2 * convexSeq 3 ∧ (3 : ℝ) * convexSeq 3 ≤ 3 * convexSeq 3 := by
  constructor
  · have := mul_le_mul_of_increments_monotoneOn (by norm_num [convexSeq])
      convexSeq_strictMonoOn.monotoneOn (i := 2) (by norm_num)
    norm_num at this ⊢
    linarith
  · have := mul_le_mul_of_increments_monotoneOn (by norm_num [convexSeq])
      convexSeq_strictMonoOn.monotoneOn (i := 3) (by norm_num)
    norm_num at this
    linarith

private theorem concaveSeq_antitoneOn :
    AntitoneOn (fun k => concaveSeq (k + 1) - concaveSeq k) (Set.Iio 3) := by
  intro p hp q hq hpq
  have hp' : p < 3 := Set.mem_Iio.1 hp
  have hq' : q < 3 := Set.mem_Iio.1 hq
  interval_cases q <;> interval_cases p <;> norm_num [concaveSeq]

private theorem concaveSeq_strictAntiOn :
    StrictAntiOn (fun k => concaveSeq (k + 1) - concaveSeq k) (Set.Iio 3) := by
  intro p hp q hq hpq
  have hp' : p < 3 := Set.mem_Iio.1 hp
  have hq' : q < 3 := Set.mem_Iio.1 hq
  interval_cases q <;> interval_cases p <;> norm_num [concaveSeq]

/-- The concave sequence is strictly above the chord at both interior indices. -/
example :
    (1 : ℝ) * concaveSeq 3 < 3 * concaveSeq 1 ∧ (2 : ℝ) * concaveSeq 3 < 3 * concaveSeq 2 := by
  constructor
  · have := mul_lt_mul_of_increments_strictAntiOn (by norm_num [concaveSeq])
      concaveSeq_strictAntiOn (i := 1) (by norm_num) (by norm_num)
    norm_num at this ⊢
    linarith
  · have := mul_lt_mul_of_increments_strictAntiOn (by norm_num [concaveSeq])
      concaveSeq_strictAntiOn (i := 2) (by norm_num) (by norm_num)
    norm_num at this ⊢
    linarith

/-- A concave sequence is weakly above the chord at an interior index. -/
example : (2 : ℝ) * concaveSeq 3 ≤ 3 * concaveSeq 2 := by
  have := mul_le_mul_of_increments_antitoneOn (by norm_num [concaveSeq]) concaveSeq_antitoneOn
    (i := 2) (by norm_num)
  norm_num at this ⊢
  linarith

private theorem valleySeq_isUnimodal :
    IsUnimodal (fun k => -(valleySeq (k + 1) - valleySeq k)) (4 - 1) := by
  refine ⟨2, by norm_num, fun i hi => ?_, fun i h2i hi => ?_⟩
  · interval_cases i <;> norm_num [valleySeq]
  · obtain rfl : i = 2 := by omega
    norm_num [valleySeq]

/-- The valley sequence is at the chord at the index `1`, so it is at or below the chord at the
indices `2` and `3`. -/
example :
    (4 : ℝ) * valleySeq 2 ≤ 2 * valleySeq 4 ∧ (4 : ℝ) * valleySeq 3 ≤ 3 * valleySeq 4 := by
  constructor
  · have := mul_le_mul_of_increments_valley (N := 4) (by norm_num [valleySeq])
      valleySeq_isUnimodal (j := 1) (k := 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [valleySeq])
    norm_num at this ⊢
    linarith
  · have := mul_le_mul_of_increments_valley (N := 4) (by norm_num [valleySeq])
      valleySeq_isUnimodal (j := 1) (k := 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [valleySeq])
    norm_num at this ⊢
    linarith

/-- It is strictly below the chord at the index `2`, so also at the index `3`. -/
example : (4 : ℝ) * valleySeq 3 < 3 * valleySeq 4 := by
  have := mul_lt_mul_of_increments_valley (N := 4) (by norm_num [valleySeq]) valleySeq_isUnimodal
    (j := 2) (k := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num [valleySeq])
  norm_num at this ⊢
  linarith

private theorem hillSeq_isUnimodal :
    IsUnimodal (fun k => hillSeq (k + 1) - hillSeq k) (3 - 1) := by
  refine ⟨0, by norm_num, fun i hi => absurd hi (by omega), fun i _ hi => ?_⟩
  interval_cases i <;> norm_num [hillSeq]

/-- The hill sequence is strictly above the chord at the index `1`, so also at the index `2`. -/
example : (2 : ℝ) * hillSeq 3 < 3 * hillSeq 2 := by
  have := mul_lt_mul_of_increments_hill (N := 3) (by norm_num [hillSeq]) hillSeq_isUnimodal
    (j := 1) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num [hillSeq])
  norm_num at this ⊢
  linarith

/-- The weak form of the same crossing. -/
example : (2 : ℝ) * hillSeq 3 ≤ 3 * hillSeq 2 := by
  have := mul_le_mul_of_increments_hill (N := 3) (by norm_num [hillSeq]) hillSeq_isUnimodal
    (j := 1) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num [hillSeq])
  norm_num at this ⊢
  linarith

end MathlibExtTest.Order.SequenceChord
