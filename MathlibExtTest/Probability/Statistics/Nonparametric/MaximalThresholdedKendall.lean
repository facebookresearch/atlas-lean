/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.Nonparametric.MaximalThresholdedKendall
import Mathlib.Data.List.MinMax
import Mathlib.Tactic.NormNum

/-! # Boundary checks for the maximal thresholded Kendall statistic -/

open MathlibExt.Probability.Statistics
open maximalThresholdedKendall

-- No one-based cutoff of rank `⌊n/2⌋` exists at these sizes.
example : maximalThresholdedKendall ([] : List (ℕ × ℕ)) = ⊥ := rfl
example : maximalThresholdedKendall [(2, 3)] = ⊥ := rfl

-- At size five the cutoffs start at rank two, not at the median (rank three).
example : upperCutoffs [1, 2, 3, 3, 5] = [2, 3, 3, 5] := by
  unfold upperCutoffs
  rw [List.mergeSort_of_pairwise (by decide)]
  rfl

-- Both inequalities are inclusive. The two repeated observations are distinct
-- positions: their mutual comparisons contribute zero, and four of six give +1.
example : atCutoff [(1, 7), (1, 7), (3, 9)] (1, 7) =
    ((2 / 3 * Real.sqrt (27 / 11) : ℝ) : WithBot ℝ) := by
  change ((4 / ((3 : ℝ) * (3 - 1)) * Real.sqrt (9 * 3 * (3 - 1) / (2 * (2 * 3 + 5))) : ℝ) :
    WithBot ℝ) = _
  norm_num

-- A tie on just the first coordinate contributes zero, not −1 or +1.
example : atCutoff [(1, 4), (1, 7)] (1, 4) = ((0 : ℝ) : WithBot ℝ) := by
  change ((((0 : ℤ) : ℝ) / ((2 : ℝ) * (2 - 1)) * Real.sqrt (9 * 2 * (2 - 1) /
    (2 * (2 * 2 + 5))) : ℝ) : WithBot ℝ) = _
  norm_num

-- A higher second-coordinate cutoff keeps a concordant pair. The whole sample
-- has two discordant pairs and just one concordant pair, so returning only the
-- score at the lowest cutoffs cannot satisfy this bound.
example : ((1 : ℝ) : WithBot ℝ) ≤ maximalThresholdedKendall [(0, 1), (1, 2), (2, 0)] := by
  let s : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 0)]
  change _ ≤ maximalThresholdedKendall s
  have h : ¬ s.length < 2 := by decide
  unfold maximalThresholdedKendall
  simp only [h, ite_false]
  apply List.le_max_of_le (x := atCutoff s (0, 1))
  · apply List.mem_map_of_mem
    apply List.mem_product.mpr
    constructor <;> simp [s, upperCutoffs]
  · change (↑(1 : ℝ) : WithBot ℝ) ≤ ↑((2 / ((2 : ℝ) * (2 - 1))) *
      Real.sqrt (9 * 2 * (2 - 1) / (2 * (2 * 2 + 5))))
    norm_num

-- Raising just one cutoff leaves one observation.
example : atCutoff [(1, 7), (1, 7), (3, 9)] (2, 7) = ⊥ := rfl

-- For two discordant observations the only valid rectangle uses the first coordinate
-- of one row and the second of the other. Invalid rectangles cannot beat a negative score.
example : maximalThresholdedKendall [(0, 2), (2, 0)] = ((-1 : ℝ) : WithBot ℝ) := by
  have hx : upperCutoffs [0, 2] = [0, 2] := by simp [upperCutoffs]
  have hy : upperCutoffs [2, 0] = [0, 2] := by simp [upperCutoffs]
  unfold maximalThresholdedKendall
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, lt_self_iff_false, ite_false,
    List.map_cons, List.map_nil, hx, hy]
  change max (atCutoff [(0, 2), (2, 0)] (0, 0))
    (max ⊥ (max ⊥ (max ⊥ (⊥ : WithBot ℝ)))) = _
  simp only [max_self, max_bot_right]
  change ((((-2 : ℤ) : ℝ) / ((2 : ℝ) * (2 - 1)) * Real.sqrt (9 * 2 * (2 - 1) /
    (2 * (2 * 2 + 5))) : ℝ) : WithBot ℝ) = _
  norm_num
