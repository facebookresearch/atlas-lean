/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.OptimalTransport.DiracBarycenter

open MeasureTheory QuadraticTransport
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

example : transportCost 2 (⟨Measure.dirac (3 : ℝ), inferInstance⟩ : ProbabilityMeasure ℝ)
    ⟨Measure.dirac 1, inferInstance⟩ = 4 := by
  refine (transportCost_two_dirac_right (Measure.dirac (3 : ℝ)).toProbabilityMeasure 1).trans ?_
  change (∫⁻ x, ENNReal.ofReal (dist (1 : ℝ) x ^ 2) ∂Measure.dirac 3) = 4
  rw [lintegral_dirac]
  norm_num [Real.dist_eq]
