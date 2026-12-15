/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Fourier.OrnsteinUhlenbeckUniqueness

/-! # Tests for uniqueness for the stationary Ornstein–Uhlenbeck equation -/

namespace MathlibExtTest.Analysis.Fourier.OrnsteinUhlenbeckUniqueness

open MathlibExt.Analysis.Fourier.OrnsteinUhlenbeck

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ι : Type*} [Fintype ι]

-- The coefficient `δ` may be negative: uniqueness does not use its sign.
example (b : OrthonormalBasis ι ℝ V) (y : V) {u : V → ℝ} (hu : ContDiff ℝ 2 u) {C : ℝ}
    (hdec : ∀ x, (1 + ‖x‖) ^ (Module.finrank ℝ V + 2) *
      (‖u x‖ + ‖fderiv ℝ u x‖ + ‖fderiv ℝ (fderiv ℝ u) x‖) ≤ C)
    (heq : ∀ x, (Fintype.card ι : ℝ) * u x + fderiv ℝ u x (x - y) +
      (-1) * ∑ i, fderiv ℝ (fun z => fderiv ℝ u z (b i)) x (b i) = 0)
    (hint : ∫ x, u x = 0) : u = 0 :=
  eq_zero_of_ou_real b y hu hdec heq hint

-- Polynomial decay of order `dim + 2` gives integrability.
example {g : V → ℝ} (hg : Continuous g) {C : ℝ}
    (h : ∀ x, (1 + ‖x‖) ^ (Module.finrank ℝ V + 2) * ‖g x‖ ≤ C) :
    MeasureTheory.Integrable g :=
  (integrable_of_poly_decay hg.aestronglyMeasurable h).1

end MathlibExtTest.Analysis.Fourier.OrnsteinUhlenbeckUniqueness
