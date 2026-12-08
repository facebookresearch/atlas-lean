/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.KendallTau
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory ProbabilityTheory

noncomputable section

-- The two ordered pairs of distinct atoms each have mass one and score +1. The equal
-- pairs tie. The value 2 is intentional: the input is not a probability measure.
example : kendallTau (Measure.dirac ((0, 0) : ℝ × ℝ) + Measure.dirac (1, 1)) = 2 := by
  let d (x : ℝ) := Measure.dirac ((x, x) : ℝ × ℝ)
  let ν := d 0 + d 1
  let K := fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
    Real.sign (z.1.1 - z.2.1) * Real.sign (z.1.2 - z.2.2)
  change (∫ x, K (MeasurableEquiv.finTwoArrow x) ∂(Measure.pi fun _ => ν)) = 2
  rw [← integral_map_equiv, (measurePreserving_finTwoArrow ν).map_eq]
  simp only [ν, d, Measure.add_prod, Measure.prod_add, Measure.dirac_prod_dirac]
  rw [integral_add_measure, integral_add_measure, integral_add_measure]
  · norm_num [integral_dirac, K, Real.sign]
  all_goals first | exact integrable_dirac (by simp) |
    exact (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))
