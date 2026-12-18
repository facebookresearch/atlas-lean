/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.EarthScience.PlotBasalAreaDensity
import Mathlib.Tactic.NormNum

/-! # Tests for plot basal-area density -/

open EarthScience
open scoped NNReal

variable {ι : Type*} (T : Finset ι) (g : ι → ℝ≥0) (a : ℝ≥0)

-- Expanding the total by the reciprocal of the surveyed hectares gives the density.
example (ha : 0 < a) :
    (plotBasalAreaDensity T g a).2.2 = some ((∑ i ∈ T, g i) * (1 / a)) := by
  simp [plotBasalAreaDensity, ha, div_eq_mul_inv]

-- A visited plot with no eligible stems still counts toward surveyed land.
example (ha : 0 < a) : plotBasalAreaDensity ∅ g a = (0, a, some 0) := by
  simp [plotBasalAreaDensity, ha]

example : plotBasalAreaDensity T g 0 = (∑ i ∈ T, g i, 0, none) := by
  simp [plotBasalAreaDensity]

-- Two distinct stems with the same cross section both count on a quarter hectare.
example : plotBasalAreaDensity ({1, 2} : Finset ℕ) (fun _ => 1 / 16) (1 / 4) =
    (1 / 8, 1 / 4, some (1 / 2)) := by
  norm_num [plotBasalAreaDensity, Finset.sum_insert]
