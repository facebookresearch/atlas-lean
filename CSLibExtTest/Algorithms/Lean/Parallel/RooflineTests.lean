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
example : rooflineModel 12 3 (2 / 1) = 6 := by
  rw [rooflineModel_eq_min]
  norm_num [min_def]

example : rooflineModel 12 3 (8 / 2) = 12 := by
  rw [rooflineModel_eq_min]
  norm_num [min_def]

example : rooflineModel 12 3 (10 / 2) = 12 := by
  rw [rooflineModel_eq_min]
  norm_num [min_def]

-- The total formula also evaluates at the zero-intensity boundary.
example : rooflineModel 12 3 0 = 0 := by
  rw [rooflineModel_eq_min]
  norm_num [min_def]

-- The model can be used as a function of intensity on the physical domain.
example : MonotoneOn (rooflineModel 12 3) (Set.Ioi 0) := by
  intro x _ y _ hxy
  rw [rooflineModel_eq_min, rooflineModel_eq_min]
  exact min_le_min_left _ (mul_le_mul_of_nonneg_left hxy (by norm_num))

-- Regime client: the bandwidth term is the value of the model and is less than the peak.
example : rooflineModel 12 3 (2 / 1) = 6 ∧ (3 : ℝ) * (2 / 1) < 12 := by
  have below : (2 : ℝ) / 1 < 12 / 3 := by norm_num
  have h := rooflineModel_of_lt_ridge (by norm_num : (0 : ℝ) < 3) below
  exact ⟨h.1.trans (by norm_num), h.2⟩

-- Eight operations in two bytes give intensity 4, exactly on the ridge: both roofs give 12.
example : rooflineModel 12 3 (8 / 2) = 12 ∧ (3 : ℝ) * (8 / 2) = 12 := by
  have ridge : (12 : ℝ) / 3 = 8 / 2 := by norm_num
  exact ⟨rooflineModel_of_ridge_le (by norm_num) ridge.le, by norm_num⟩

-- Ten operations in two bytes give intensity 5. The bandwidth term is 15, but the roof is 12.
example : rooflineModel 12 3 (10 / 2) = 12 ∧ (3 : ℝ) * (10 / 2) = 15 := by
  have above : (12 : ℝ) / 3 < 10 / 2 := by norm_num
  exact ⟨rooflineModel_of_ridge_le (by norm_num) above.le, by norm_num⟩

-- A client can classify a run doing four operations per DRAM byte without cancelling a quotient.
example (traffic : ℝ) (traffic_pos : 0 < traffic) :
    rooflineModel 12 3 (4 * traffic / traffic) = 12 := by
  rw [rooflineModel_of_traffic (by norm_num : (0 : ℝ) < 3) traffic_pos]
  norm_num
