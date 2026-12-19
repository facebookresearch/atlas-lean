/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.QuantileLayerEntropy

open MeasureTheory Set

-- For mass two the missing multiplier really is the total mass, not an additive constant.
example :
    let σ := volume.restrict (Icc (0 : ℝ) 1)
    let ξ := volume.restrict (Icc (0 : ℝ) 2)
    2 * (∫ _ : ℝ, (∫ _ : ℝ, (2 : ℝ)⁻¹ * Real.log (2 : ℝ)⁻¹ ∂ξ) ∂σ) +
      (∫ _ : ℝ, (2 : ℝ) * Real.log 2 ∂σ) = 0 := by
  dsimp only
  simp only [integral_const, measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc,
    sub_zero, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2), smul_eq_mul, Real.log_inv]
  ring
