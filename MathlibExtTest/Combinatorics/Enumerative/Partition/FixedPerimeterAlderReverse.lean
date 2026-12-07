/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.IntervalCases
import MathlibExt.Combinatorics.Enumerative.Partition.FixedPerimeterAlderCounting
import MathlibExt.Combinatorics.Enumerative.Partition.FixedPerimeterAlderReverse
import MathlibExt.Combinatorics.Enumerative.Partition.FixedPerimeterDistinctArmLeg
import MathlibExt.Combinatorics.Enumerative.Partition.FixedPerimeterPMResidueArmLeg

open MetaMathlibExt
open scoped BigOperators

-- At d = 2, a = 1 and n = 8, only lengths 1, 2 and 3 occur, contributing 1, 5 and 3.
private theorem distinct_eight : perimeterDistinctCount 2 1 8 = 9 := by
  rw [perimeterDistinctCount_eq_sum_armLegCount]
  calc
    _ = ∑ j ∈ Finset.range 8, (if j = 0 then 1 else if j = 1 then 5 else if j = 2 then 3 else 0) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt := Finset.mem_range.mp hj
      have h := perimeterDistinctArmLegCount_ne_zero_iff_and_eq_choose (d := 2) (a := 1)
        (m := 8 - j) (k := j + 1) (by decide) (by decide) (by omega) (by omega) (by decide)
      by_cases hj' : 1 + 2 * (j + 1 - 1) ≤ 8 - j
      · rw [h.2 hj']
        have hj2 : j ≤ 2 := by omega
        interval_cases j <;> decide
      · rw [not_not.mp (mt h.1.mp hj')]
        simp [show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega]
    _ = 9 := by decide

-- The allowable largest parts at the same perimeter are 1, 4 and 6, contributing 1, 5 and 6.
private theorem residues_eight : perimeterPMResidueCount 2 1 8 = 12 := by
  rw [perimeterPMResidueCount_eq_sum_armLegCount]
  calc
    _ = ∑ m ∈ Finset.Icc 1 8, (if m = 1 then 1 else if m = 4 then 5 else if m = 6 then 6 else 0) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      obtain ⟨hm1, hm8⟩ := Finset.mem_Icc.mp hm
      have h := perimeterPMResidueArmLegCount_ne_zero_iff_and_eq_choose (d := 2) (a := 1)
        (m := m) (k := 8 + 1 - m) (by decide) (by decide) hm1 (by omega) (by decide)
      interval_cases m <;> first
        | rw [h.2.1 (by decide) (by decide)]; decide
        | rw [h.2.2 (by decide) (by decide)]; decide
        | rw [not_not.mp (mt h.1.mp (by decide))]; decide
    _ = 12 := by decide

example : perimeterDistinctCount 2 1 8 < perimeterPMResidueCount 2 1 8 := by
  rw [distinct_eight, residues_eight]
  decide

-- With a = 2 and n = 1, the only possible arm/leg pair has both counts zero.
example : perimeterDistinctCount 2 2 1 = 0 ∧ perimeterPMResidueCount 2 2 1 = 0 := by
  have hD := (perimeterDistinctArmLegCount_ne_zero_iff_and_eq_choose
    (d := 2) (a := 2) (m := 1) (k := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have hR := (perimeterPMResidueArmLegCount_ne_zero_iff_and_eq_choose
    (d := 2) (a := 2) (m := 1) (k := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)).1
  rw [perimeterDistinctCount_eq_sum_armLegCount, perimeterPMResidueCount_eq_sum_armLegCount]
  simp [not_not.mp (mt hD.mp (by decide)), not_not.mp (mt hR.mp (by decide))]

example : perimeterDistinctCount 2 1 8 ≤ perimeterPMResidueCount 2 1 8 :=
  perimeterDistinctCount_le_perimeterPMResidueCount (by decide) (by decide) (by decide) (by decide)
