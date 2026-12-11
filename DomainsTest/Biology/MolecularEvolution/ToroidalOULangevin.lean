/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.MolecularEvolution.ToroidalOULangevin

open MeasureTheory Matrix ProbabilityTheory.AngularGaussian Biology.ToroidalLangevin WithLp
open scoped ENNReal

-- At zero lag the unwrapped mean is the chosen lift, not just the principal angle.
example {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (μ x : Fin p → ℝ) (m : Fin p → ℤ) :
    ouWindingMean 0 A μ x m = liftAngle x m := by
  simp [ouWindingMean]

-- A zero-lag Dirac transition must not be interpreted as a Gaussian Lebesgue density.
example {p : ℕ} (A Σ : Matrix (Fin p) (Fin p) ℝ) : ouNoiseCovariance 0 A Σ = 0 := by
  simp [ouNoiseCovariance]

-- The whole mixture is normalized, with no finite truncation of the winding vectors.
example {p : ℕ} (t : ℝ) (A Σ : Matrix (Fin p) (Fin p) ℝ) (μ x : Fin p → ℝ)
    (hC : ((1 / 2 : ℝ) • (A⁻¹ * Σ)).PosDef) (hΓ : (ouNoiseCovariance t A Σ).PosDef) :
    ∫⁻ y in angleCell p, wrappedOUConditional t A Σ μ x (ofLp y) = 1 := by
  have hw := windingWeight_probability μ x hC
  have h := wrappedOUConditional_lintegral t A Σ μ x hΓ (g := fun _ => 1)
    measurable_const (fun _ _ => rfl)
  simpa [← ENNReal.ofReal_tsum_of_nonneg (fun k => (hw.1 k).le) hw.2.summable, hw.2.tsum_eq] using h
