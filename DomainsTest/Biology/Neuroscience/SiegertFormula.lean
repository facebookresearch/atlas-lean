/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.SiegertFormula
public import MathlibExt.Probability.BrownianMotionExistence

/-!
# Tests for the Siegert formula

The error function vanishes at `0`, Siegert's time vanishes when the neuron starts at the
threshold, and the hypotheses of `integral_firingTime` can be met: Doob's time change of a
Brownian motion with every path continuous is an Ornstein–Uhlenbeck process started at `0` with
every path continuous, for every rate `1/τ` and noise amplitude `σ / √τ`. On that process the
Siegert formula gives the mean firing time.
-/

@[expose] public section

open MeasureTheory Real ProbabilityTheory
open scoped NNReal

namespace DomainsTest.Biology.Neuroscience.SiegertFormula

open WantedExt.Biology.Neuroscience.SiegertFormulaWanted

example : erf 0 = 0 := by simp [erf]

example (τ μ σ θ : ℝ) : siegertTime τ μ σ θ θ = 0 := by simp [siegertTime]

/-- An Ornstein–Uhlenbeck process started at `0` with every path continuous exists for every
`θ > 0` and `σ`. -/
theorem exists_continuous {θ : ℝ} (hθ : 0 < θ) (σ : ℝ) :
    ∃ μ : Measure (ℝ≥0 → ℝ), IsProbabilityMeasure μ ∧ ∃ X : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ,
      IsOrnsteinUhlenbeckFromZero θ σ X μ ∧ ∀ ω, Continuous fun t => X t ω := by
  obtain ⟨μ, hB⟩ := exists_isPreBrownianReal_eval
  have := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨W, -, hWc, -, hW⟩ :=
    hB.exists_isBrownianReal_modification fun t => measurable_pi_apply t
  refine ⟨μ, this, ouOfBrownian θ σ W,
    hW.toIsPreBrownianReal.isOrnsteinUhlenbeckFromZero_ouOfBrownian hθ σ, fun ω => ?_⟩
  have hc : Continuous (ouClock θ) := continuous_real_toNNReal.comp (by fun_prop)
  exact (continuous_const.mul (continuous_exp.comp
    (continuous_const.mul NNReal.continuous_coe))).mul ((hWc ω).comp hc)

/-- The Siegert formula holds on a concrete probability space, so its hypotheses are not
vacuous. -/
example (τ μ σ V₀ θ : ℝ) (hτ : 0 < τ) (hσ : 0 < σ) (hV₀ : V₀ < θ) :
    ∃ P : Measure (ℝ≥0 → ℝ), IsProbabilityMeasure P ∧ ∃ X : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ,
      ∫ ω, firingTimeValue τ μ V₀ θ X ω ∂P = siegertTime τ μ σ V₀ θ := by
  obtain ⟨P, hP, X, hX, hcont⟩ := exists_continuous (one_div_pos.2 hτ) (σ / √τ)
  exact ⟨P, hP, X, (integral_firingTime P τ μ σ V₀ θ hτ hσ hV₀ X hX hcont).2.2⟩

end DomainsTest.Biology.Neuroscience.SiegertFormula
