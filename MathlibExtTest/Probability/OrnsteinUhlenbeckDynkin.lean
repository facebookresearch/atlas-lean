/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.OrnsteinUhlenbeckFirstPassage
public import MathlibExt.Probability.BrownianMotionExistence

/-!
# Tests for the Dynkin martingale of the Ornstein–Uhlenbeck process

An Ornstein–Uhlenbeck process started at `0` with measurable coordinates and every path
continuous exists (Doob's time change of a continuous Brownian motion), so the hypotheses of
`IsOrnsteinUhlenbeckFromZero.martingale_dynkin` and
`IsOrnsteinUhlenbeckFromZero.integral_hittingAfter` can be met. For the identity function the
Dynkin martingale is `x₀ e^{-θt} + X t + θ ∫₀ᵗ (x₀ e^{-θr} + X r) dr`, the integrated Langevin
equation.
-/

@[expose] public section

open MeasureTheory Real ProbabilityTheory ProbabilityTheory.OrnsteinUhlenbeck
open scoped NNReal

namespace MathlibExtTest.Probability.OrnsteinUhlenbeckDynkin

/-- An Ornstein–Uhlenbeck process started at `0`, with measurable coordinates and every path
continuous, exists for every `θ > 0` and `σ`. -/
theorem exists_continuous {θ : ℝ} (hθ : 0 < θ) (σ : ℝ) :
    ∃ μ : Measure (ℝ≥0 → ℝ), IsProbabilityMeasure μ ∧ ∃ X : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ,
      IsOrnsteinUhlenbeckFromZero θ σ X μ ∧ (∀ t, StronglyMeasurable (X t)) ∧
        ∀ ω, Continuous fun t => X t ω := by
  obtain ⟨μ, hB⟩ := exists_isPreBrownianReal_eval
  have := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨W, hWm, hWc, -, hW⟩ :=
    hB.exists_isBrownianReal_modification fun t => measurable_pi_apply t
  refine ⟨μ, this, ouOfBrownian θ σ W,
    hW.toIsPreBrownianReal.isOrnsteinUhlenbeckFromZero_ouOfBrownian hθ σ, fun t => ?_,
    fun ω => ?_⟩
  · exact (measurable_const.mul (hWm _)).stronglyMeasurable
  · have hc : Continuous (ouClock θ) := continuous_real_toNNReal.comp (by fun_prop)
    exact (continuous_const.mul (continuous_exp.comp
      (continuous_const.mul NNReal.continuous_coe))).mul ((hWc ω).comp hc)

/-- The Dynkin martingale of the identity function. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {θ σ : ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsOrnsteinUhlenbeckFromZero θ σ X P) (hσ : σ ≠ 0)
    (hm : ∀ t, StronglyMeasurable (X t)) (hcont : ∀ ω, Continuous fun t => X t ω) (x₀ : ℝ) :
    Martingale (fun (t : ℝ≥0) ω => ouPath θ x₀ X t ω -
        ∫ r in (0 : ℝ)..t, -θ * ouPath θ x₀ X r ω) (Filtration.natural X hm) P := by
  have h := hX.martingale_dynkin hσ hm hcont x₀ (f := id) (fun x => hasDerivAt_id x)
    (fun _ => hasDerivAt_const _ _) continuous_const (C := 1) (K := 1) zero_le_one
    (fun x => by
      simpa using (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp |x|))
    (fun x => by simp)
    (fun x => by simp only [abs_zero, one_mul]; positivity)
  simpa [ouGen] using h

end MathlibExtTest.Probability.OrnsteinUhlenbeckDynkin
