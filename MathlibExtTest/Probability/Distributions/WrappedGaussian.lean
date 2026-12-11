/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.WrappedGaussianScore
open MeasureTheory Matrix ProbabilityTheory ProbabilityTheory.AngularGaussian WithLp
open scoped ENNReal

-- At the centre the angular-to-unit-lattice bridge has zero argument, even for correlated C.
example {p : ℕ} (μ : Fin p → ℝ) {C : Matrix (Fin p) (Fin p) ℝ} (hC : C.PosDef) :
    wrappedNormalDensity μ C μ = ((Real.sqrt (2 * Real.pi)) ^ p)⁻¹ *
      hC.inv.periodizedGaussian (2 * Real.pi) 0 := by
  have hz : (fun i => (μ i - μ i) / (2 * Real.pi)) = (0 : Fin p → ℝ) := by
    ext i
    simp
  simpa only [hz] using wrappedNormalDensity_eq_periodizedGaussian μ μ hC

-- The periodic representation must have total mass one on the half-open cell.
example {p : ℕ} (μ : Fin p → ℝ) {C : Matrix (Fin p) (Fin p) ℝ} (hC : C.PosDef) :
    ∫⁻ x in angleCell p, ENNReal.ofReal (wrappedNormalDensity μ C (ofLp x)) = 1 := by
  simpa using lintegral_wrappedNormalDensity μ hC (g := fun _ => 1) measurable_const
    (fun _ _ => rfl)

-- Changing the representative must shift the winding index, not the density.
example {p : ℕ} (μ x : Fin p → ℝ) (C : Matrix (Fin p) (Fin p) ℝ) (k m : Fin p → ℤ) :
    windingWeight μ C (liftAngle x k) m = windingWeight μ C x (k + m) := by
  simp [windingWeight, wrappedNormalDensity_lift, liftAngle_add]

-- A zero direction gives zero score, including in dimension zero.
example {p : ℕ} (μ x : Fin p → ℝ) {C : Matrix (Fin p) (Fin p) ℝ} (hC : C.PosDef) :
    HasDerivAt (fun s : ℝ => Real.log (wrappedNormalDensity μ C (x + s • (0 : Fin p → ℝ))))
      0 0 := by
  simpa only [zero_dotProduct, neg_zero, mul_zero, tsum_zero] using
    hasDerivAt_log_wrappedNormalDensity μ x 0 hC
