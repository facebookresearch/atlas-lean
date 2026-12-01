/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Parallel.Roofline
import Mathlib.Tactic.NormNum

open Cslib.Algorithms.Lean.Parallel

-- Compute the minimum directly, without invoking either regime theorem. The intensities
-- 2, 4, and 5 are below, at, and above the ridge 12 / 3, respectively.
example : rooflineModel 12 3 (by norm_num) (by norm_num) (2 / 1) (by norm_num) = 6 := by
  rw [rooflineModel_eq_min]
  norm_num [min_def]

example : rooflineModel 12 3 (by norm_num) (by norm_num) (8 / 2) (by norm_num) = 12 := by
  rw [rooflineModel_eq_min]
  norm_num [min_def]

example : rooflineModel 12 3 (by norm_num) (by norm_num) (10 / 2) (by norm_num) = 12 := by
  rw [rooflineModel_eq_min]
  norm_num [min_def]

-- Regime clients. Two operations in one byte fall below the ridge, with bandwidth roof 6.
example : rooflineModel 12 3 (by norm_num) (by norm_num) (2 / 1) (by norm_num) = 6 := by
  have intensity_eq : (2 : ℝ) / 1 = 2 := by norm_num
  have below : (2 : ℝ) / 1 < 12 / 3 := by norm_num
  rw [rooflineModel_of_lt_ridge _ _ _ below, intensity_eq]
  norm_num

-- Eight operations in two bytes give intensity 4, exactly on the ridge: both roofs give 12.
example : rooflineModel 12 3 (by norm_num) (by norm_num) (8 / 2) (by norm_num) = 12 ∧
    (3 : ℝ) * (8 / 2) = 12 := by
  have ridge : (12 : ℝ) / 3 = 8 / 2 := by norm_num
  exact ⟨rooflineModel_of_ridge_le _ _ _ ridge.le, by norm_num⟩

-- Ten operations in two bytes give intensity 5. The bandwidth term is 15, but the roof is 12.
example : rooflineModel 12 3 (by norm_num) (by norm_num) (10 / 2) (by norm_num) = 12 ∧
    (3 : ℝ) * (10 / 2) = 15 := by
  have above : (12 : ℝ) / 3 < 10 / 2 := by norm_num
  exact ⟨rooflineModel_of_ridge_le _ _ _ above.le, by norm_num⟩

-- A client can classify a run doing four operations per DRAM byte without cancelling a quotient.
example (traffic : ℝ) (traffic_pos : 0 < traffic) :
    rooflineModel 12 3 (by norm_num) (by norm_num) (4 * traffic / traffic)
      (div_pos (mul_pos (by norm_num) traffic_pos) traffic_pos) = 12 := by
  rw [rooflineModel_of_traffic _ _ (mul_pos (by norm_num : (0 : ℝ) < 4) traffic_pos) traffic_pos]
  norm_num
