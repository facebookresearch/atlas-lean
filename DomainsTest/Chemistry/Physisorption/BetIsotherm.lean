/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Physisorption.BetIsotherm
import Mathlib.Tactic.NormNum

/-!
# Checks for the BET adsorption isotherm

The values below fix the uptake scale, the BET plot coefficients, and the behavior of the
model for a positive constant less than one (a negative BET slope).
-/

namespace Domains.Chemistry.Physisorption.BetIsotherm

open Set

-- At C = 4 and x = 1/3, direct substitution gives exactly one monolayer.
private theorem monolayer_third : betUptake 1 4 (1 / 3) = 1 := by
  norm_num [betUptake]

-- The characterization singles out the same pressure without assuming a value for x.
example {x : ℝ} (hx : x ∈ Ioo 0 1) : betUptake 1 4 x = 1 ↔ x = 1 / 3 := by
  rw [betUptake_eq_monolayer_iff (by norm_num) (by norm_num) hx,
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num : (0 : ℝ) ≤ 2)).mpr (by norm_num)]
  norm_num

-- Away from the monolayer point: n = 16/5, intercept = 1/8, slope = 3/8, ordinate = 5/16.
private theorem uptake_half : betUptake 2 4 (1 / 2) = 16 / 5 := by
  norm_num [betUptake]

example : betLinearTerm (betUptake 2 4 (1 / 2)) (1 / 2) = 5 / 16 := by
  rw [uptake_half]
  norm_num [betLinearTerm]

-- Conversely, the fitted line determines the unknown uptake at x = 1/2.
private theorem uptake_from_ordinate {n : ℝ} (hn : n ≠ 0)
    (hplot : (1 / 2) / (n * (1 - 1 / 2)) = 5 / 16) : n = 16 / 5 := by
  rw [← uptake_half]
  apply (eq_betUptake_iff_linear (by norm_num) (by norm_num)
    (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)).mpr
  exact ⟨hn, hplot.trans (by norm_num)⟩

-- The admissible fit with intercept 1 and slope -1/2 returns nₘ = 2 and C = 1/2.
private theorem negative_slope_fit :
    betMonolayerCapacity (-1 / 2) 1 = 2 ∧ betConstant (-1 / 2) 1 = 1 / 2 := by
  norm_num [betMonolayerCapacity, betConstant]

-- Strict monotonicity includes the left endpoint even for C < 1.
example {x y : ℝ} (hx : x ∈ Ico 0 1) (hy : y ∈ Ico 0 1) (hxy : x < y) :
    betUptake 1 (1 / 2) x < betUptake 1 (1 / 2) y :=
  strictMonoOn_betUptake (by norm_num) (by norm_num) hx hy hxy

private theorem small_constant_values : betUptake 1 (1 / 2) 0 = 0 ∧
    betUptake 1 (1 / 2) (1 / 3) = 3 / 10 ∧ betUptake 1 (1 / 2) (2 / 3) = 3 / 2 := by
  norm_num [betUptake]

-- A derivative value for C < 1 distinguishes the sign of the quadratic correction.
example : HasDerivAt (betUptake 1 (1 / 2)) (28 / 9) (1 / 2) := by
  convert hasDerivAt_betUptake (nₘ := 1) (C := 1 / 2) (by norm_num)
    (by norm_num : (1 / 2 : ℝ) ∈ Ico 0 1) using 1
  norm_num

end Domains.Chemistry.Physisorption.BetIsotherm
