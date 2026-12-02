/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.RationalStepProgressions
import Mathlib.Tactic.NormNum

open Finset MetaMathlibExt
open scoped Pointwise

-- Clear denominators before evaluating either sum or difference set. These two examples
-- exercise, respectively, fewer than q steps and a positive index that is a multiple of q.
private def shortProgression : Finset ℤ := {0, 3, 6, 12, 13, 14}
private def largeStep : Finset ℤ := {0, 2, 4, 8, 11, 14}

example : (shortProgression + shortProgression).card = 18 ∧
    (shortProgression - shortProgression).card = 25 := by decide

example : (largeStep + largeStep).card = 17 ∧
    (largeStep - largeStep).card = 23 := by decide

example : ¬ IsMSTDSet (realIntervalSet 3 ∪ realAPSet 4 2 (1 / 3)) := by
  apply not_isMSTDSet_intervalAP_rat_diff 3 2 4 (1 / 3) (by decide) 0 1 3
    (by decide) (by decide) (by decide) (by norm_num) (by decide)
  exact Or.inl (by decide)

example : ¬ IsMSTDSet (realIntervalSet 3 ∪ realAPSet 4 2 (3 / 2)) := by
  apply not_isMSTDSet_intervalAP_rat_diff 3 2 4 (3 / 2) (by decide) 1 1 2
    (by decide) (by decide) (by decide) (by norm_num) (by decide)
  exact Or.inr ⟨by decide, by norm_num⟩

-- At d = 2/3 the translate by one denominator has integral displacement two.
-- At d = 1/2 the central and cross differences are disjoint for m = 2 and adjacent for m = 3.
private def twoTop : Finset ℤ := {0, 3, 6, 12, 14, 16, 18}
private def disjointBands : Finset ℤ := {0, 2, 4, 8, 9, 10}
private def adjacentBands : Finset ℤ := {0, 2, 4, 8, 9, 10, 11}

private theorem rangeThree : range 3 = {0, 1, 2} := by decide

private theorem rangeFour : range 4 = {0, 1, 2, 3} := by decide

-- Check that the independent integer fixtures really describe the library's real sets.
example : twoTop.image (fun z : ℤ => (z : ℝ) / 3) =
    realIntervalSet 3 ∪ realAPSet 4 3 (2 / 3) := by
  classical
  unfold realIntervalSet realAPSet
  rw [rangeThree, rangeFour]
  ext z
  norm_num [twoTop, or_assoc, or_left_comm, or_comm]

example : disjointBands.image (fun z : ℤ => (z : ℝ) / 2) =
    realIntervalSet 3 ∪ realAPSet 4 2 (1 / 2) := by
  classical
  unfold realIntervalSet realAPSet
  change _ = (range 3).image (fun i : ℕ => (i : ℝ)) ∪
    (range 3).image (fun i : ℕ => 4 + (i : ℝ) * (1 / 2))
  rw [rangeThree]
  ext z
  norm_num [disjointBands, or_assoc, or_left_comm, or_comm]

example : adjacentBands.image (fun z : ℤ => (z : ℝ) / 2) =
    realIntervalSet 3 ∪ realAPSet 4 3 (1 / 2) := by
  classical
  unfold realIntervalSet realAPSet
  rw [rangeThree, rangeFour]
  ext z
  norm_num [adjacentBands, or_assoc, or_left_comm, or_comm]

example : (twoTop + twoTop).card = 21 ∧ (twoTop - twoTop).card = 29 := by decide

example : (disjointBands + disjointBands).card = 16 ∧
    (disjointBands - disjointBands).card = 19 := by decide

example : (adjacentBands + adjacentBands).card = 19 ∧
    adjacentBands - adjacentBands = Icc (-11) 11 := by decide

attribute [local irreducible] IsMSTDSet realIntervalSet realAPSet

example : ¬ IsMSTDSet (realIntervalSet 3 ∪ realAPSet 4 3 (2 / 3)) := by
  exact not_isMSTDSet_intervalAP_rat_diff_of_le 3 3 4 (2 / 3) (by decide) 0 2 3
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide)

example : ¬ IsMSTDSet (realIntervalSet 3 ∪ realAPSet 4 2 (1 / 2)) := by
  exact not_isMSTDSet_intervalAP_rat_diff_of_le 3 2 4 (1 / 2) (by decide) 0 1 2
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide)

example : ¬ IsMSTDSet (realIntervalSet 3 ∪ realAPSet 4 3 (1 / 2)) := by
  exact not_isMSTDSet_intervalAP_rat_diff_of_le 3 3 4 (1 / 2) (by decide) 0 1 2
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
