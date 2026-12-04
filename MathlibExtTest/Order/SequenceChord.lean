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

* The convex sequence `0, 1, 3, 6` on `{0, 1, 2, 3}` lies below the chord through `(0, 0)` and
  `(3, 6)`, and the concave sequence `0, 3, 5, 6` lies above it.
* The valley `0, 3, 4, 4, 6`, whose increments `3, 1, 0, 2` first decrease and then increase,
  crosses the chord through `(0, 0)` and `(4, 6)` once, downwards: at the index `3` it is
  already at or below the chord, and so it is at every later index below `4`.
-/

namespace MathlibExtTest.Order.SequenceChord

open MathlibExt.Order.SequenceChord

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

-- The valley sequence `0, 3, 4, 4, 6`, with increments `3, 1, 0, 2`.
private def valleySeq : ℕ → ℝ
  | 0 => 0
  | 1 => 3
  | 2 => 4
  | 3 => 4
  | _ => 6

private theorem convexSeq_mono :
    ∀ j k, j ≤ k → k < 3 → convexSeq (j + 1) - convexSeq j ≤ convexSeq (k + 1) - convexSeq k := by
  intro j k hjk hk
  interval_cases k <;> interval_cases j <;> norm_num [convexSeq]

example : (3 : ℝ) * convexSeq 2 ≤ 2 * convexSeq 3 :=
  mul_le_mul_of_increments_mono (by norm_num [convexSeq]) convexSeq_mono (by norm_num)

private theorem concaveSeq_anti :
    ∀ j k, j ≤ k → k < 3 →
      concaveSeq (k + 1) - concaveSeq k ≤ concaveSeq (j + 1) - concaveSeq j := by
  intro j k hjk hk
  interval_cases k <;> interval_cases j <;> norm_num [concaveSeq]

example : (2 : ℝ) * concaveSeq 3 ≤ 3 * concaveSeq 2 :=
  mul_le_mul_of_increments_anti (by norm_num [concaveSeq]) concaveSeq_anti (by norm_num)

private theorem valleySeq_dec :
    ∀ p q, p ≤ q → q ≤ 2 → valleySeq (q + 1) - valleySeq q ≤ valleySeq (p + 1) - valleySeq p := by
  intro p q hpq hq
  interval_cases q <;> interval_cases p <;> norm_num [valleySeq]

private theorem valleySeq_inc :
    ∀ p q, 2 ≤ p → p ≤ q → q < 4 →
      valleySeq (p + 1) - valleySeq p ≤ valleySeq (q + 1) - valleySeq q := by
  intro p q hp hpq hq
  interval_cases q <;> interval_cases p <;> norm_num [valleySeq]

-- The sequence is at the chord at the index `3` (`4 * 4 ≤ 3 * 6` is an equality), so it stays
-- at or below it at every later index below `4`; here that index is `3` itself.
example : (4 : ℝ) * valleySeq 3 ≤ 3 * valleySeq 4 :=
  mul_le_mul_of_increments_valley (N := 4) (m := 2) (by norm_num [valleySeq]) valleySeq_dec
    valleySeq_inc (by norm_num) (le_refl 3) (by norm_num) (by norm_num [valleySeq])

end MathlibExtTest.Order.SequenceChord
