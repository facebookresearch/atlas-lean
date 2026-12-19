/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianQuadrantWeightedFlux
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open MeasureTheory Real Set

-- At `r = 1/2`, `a = 1`, `b = 2`: `v = 3/4` and the exponent at the corner is `-2`.
example : (∫ x in Ioi (1 : ℝ), ∫ y in Ioi (2 : ℝ), (y - 1/2 * x) * (x - 1/2 * 2) *
      (1 / (2 * π * √(1 - (1/2) ^ 2)) *
        exp (-(x ^ 2 - 2 * (1/2) * x * y + y ^ 2) / (2 * (1 - (1/2) ^ 2))))) =
    (3/4) ^ 2 * (1 / (2 * π * √(3/4)) * exp (-2)) := by
  have h := (gaussian_quadrant_weighted_flux (r := 1/2) (by norm_num [abs_of_pos]) 1 2).2.1
  simp only at h
  rw [h]
  norm_num

-- On the diagonal `a = b = 1` at `r = 1/2`: the exponent is `-a²/(1+r) = -2/3`.
example : (∫ x in Ioi (1 : ℝ), ∫ y in Ioi (1 : ℝ), (y - 1/2 * x) * (x - 1/2 * 1) *
      (1 / (2 * π * √(1 - (1/2) ^ 2)) *
        exp (-(x ^ 2 - 2 * (1/2) * x * y + y ^ 2) / (2 * (1 - (1/2) ^ 2))))) =
    3/4 * √(3/4) * exp (-(2/3)) / (2 * π) := by
  have h := (gaussian_quadrant_weighted_flux (r := 1/2) (by norm_num [abs_of_pos]) 1 1).2.2
  simp only at h
  rw [h]
  norm_num
