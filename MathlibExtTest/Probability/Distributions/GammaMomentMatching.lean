/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.GammaMomentMatching
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory

-- An unequal mean and variance distinguish the rate from the scale.
example : gammaMeasureOfMoments 4 8 = gammaMeasure 2 (1 / 2) := by
  norm_num [gammaMeasureOfMoments]

example : IsProbabilityMeasure (gammaMeasureOfMoments 4 8) :=
  isProbabilityMeasure_gammaMeasureOfMoments (by norm_num) (by norm_num)

example : (∫ x, x ∂gammaMeasureOfMoments 4 8) = 4 :=
  integral_id_gammaMeasureOfMoments (by norm_num) (by norm_num)

example : variance id (gammaMeasureOfMoments 4 8) = 8 :=
  variance_id_gammaMeasureOfMoments (by norm_num) (by norm_num)

-- Targets 2 and 5 give nonintegral degrees of freedom 8/5 and scale 5/4.
example : (gammaMeasure (4 / 5) (1 / 2)).map (fun x => (5 / 4 : ℝ) * x) =
    gammaMeasureOfMoments 2 5 := by
  simpa only [show (2 * (2 : ℝ) ^ 2 / 5) / 2 = 4 / 5 by norm_num,
    show (5 : ℝ) / (2 * 2) = 5 / 4 by norm_num] using
    gammaMeasure_map_const_mul_eq_gammaMeasureOfMoments (m := 2) (v := 5)
      (by norm_num) (by norm_num)

-- Equal means do not identify the fit: the same mean with a different variance is ruled out.
example : ¬ ((∫ x, x ∂gammaMeasure 1 (1 / 4)) = 4 ∧
    variance id (gammaMeasure 1 (1 / 4)) = 8) := by
  rw [gammaMeasure_mean_variance_eq_iff (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  norm_num
