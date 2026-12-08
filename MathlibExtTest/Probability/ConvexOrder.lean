/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ConvexOrder

/-! # Tests for the extended-real integral on the line -/

open MeasureTheory MathlibExt.Probability.ConvexOrder

namespace ConvexOrderTest

-- For an integrable function, the extended-real integral is its Bochner integral.
example {μ : Measure ℝ} {φ : ℝ → ℝ} (hφ : Integrable φ μ) :
    erealIntegral μ φ = ((∫ x, φ x ∂μ : ℝ) : EReal) := by
  have hp : ∫⁻ x, ENNReal.ofReal (φ x) ∂μ ≠ ⊤ := hφ.lintegral_lt_top.ne
  have hn : ∫⁻ x, ENNReal.ofReal (-φ x) ∂μ ≠ ⊤ := hφ.neg.lintegral_lt_top.ne
  unfold erealIntegral
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hφ, EReal.coe_sub,
    EReal.coe_ennreal_toReal hp, EReal.coe_ennreal_toReal hn]

-- The point mass at the origin gives the square function extended-real integral zero.
example : erealIntegral (Measure.dirac (0 : ℝ)) (fun x => x ^ 2) = 0 := by
  simp [erealIntegral, lintegral_dirac]

end ConvexOrderTest
