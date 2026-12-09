/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.CondDistrib

@[expose] public section

namespace WantedExt.Biology.PropensityScoreWanted

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory

/-- A version of `P(Z = z | S = s)` supplied by the regular conditional distribution.
Its values on null strata are determined by `condDistrib`. -/
noncomputable def treatmentProbability {Ω B : Type*}
    [MeasurableSpace Ω] [MeasurableSpace B]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Z : Ω → Bool) (S : Ω → B) (z : Bool) : B → ℝ :=
  fun s => (condDistrib Z S μ s {z}).toReal

/-- A version of `E(r | S = s, Z = z)`, obtained by dividing the conditional
`r * 1_{Z = z}` moment by the conditional treatment probability. Real division gives
zero when the denominator is zero; the theorem uses this version only almost everywhere
under overlap. Nonintegrable conditional moments have the Bochner integral's zero default. -/
noncomputable def treatmentMean {Ω B : Type*}
    [MeasurableSpace Ω] [MeasurableSpace B]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Z : Ω → Bool) (S : Ω → B)
    (r : Ω → ℝ) (z : Bool) : B → ℝ :=
  fun s => (∫ y : ℝ × Bool, if y.2 = z then y.1 else 0
    ∂condDistrib (fun ω => (r ω, Z ω)) S μ s) / treatmentProbability μ Z S z s

/-- The propensity score balances treatment, characterizes measurable balancing scores,
preserves strong ignorability, and identifies the average treatment effect.

The sample space, covariate space and score space are standard Borel spaces, `μ` is a
probability measure, and all random variables and scores are measurable. Treatment
`true` represents `1`, and `false` represents `0`. The measurable function `e` is a
version of `P(Z = true | X = x)`. Version identities and factorization are almost-everywhere
statements; overlap for this version is assumed at every covariate value. Strong
ignorability uses conditional independence of the joint pair `(r₁, r₀)`, not merely
independence of each response separately. Both real potential responses are integrable.

For every measurable `b`, balancing means Mathlib's `CondIndepFun` for `X` and `Z`
given `b ∘ X`. It holds precisely when `e(X) = f(b(X))` almost everywhere for a
measurable real function `f`. Under strong ignorability given `X`, for every
measurable balancing score `b`, the joint pair is conditionally independent of `Z`
given `b(X)`, and both treatment probabilities are strictly positive almost
everywhere for the law of `b(X)`. The difference of the
`treatmentMean` versions is integrable for that law, equals the conditional mean of
`r₁ - r₀` almost everywhere, and its integral is `E(r₁ - r₀)`. Null-stratum values do
not enter these conclusions. No finite or discrete covariate restriction is imposed.

Source: P. R. Rosenbaum and D. B. Rubin, "The Central Role of the Propensity Score in
Observational Studies for Causal Effects", Biometrika 70 (1983), 41–55,
https://doi.org/10.1093/biomet/70.1.41. -/
public theorem_wanted propensity_score_balancing_strong_ignorability
    {Ω A B : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace A] [StandardBorelSpace A]
    [MeasurableSpace B] [StandardBorelSpace B]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → A) (Z : Ω → Bool) (r₁ r₀ : Ω → ℝ) (e : A → ℝ)
    (hX : Measurable X) (hZ : Measurable Z)
    (hr₁ : Measurable r₁) (hr₀ : Measurable r₀)
    (hi₁ : Integrable r₁ μ) (hi₀ : Integrable r₀ μ)
    (he : Measurable e)
    (hpropensity : e =ᵐ[Measure.map X μ] treatmentProbability μ Z X true) :
    (X ⟂ᵢ[e ∘ X, he.comp hX; μ] Z) ∧
    (X ⟂ᵢ[X, hX; μ] Z) ∧
    (∀ (b : A → B) (hb : Measurable b),
      (X ⟂ᵢ[b ∘ X, hb.comp hX; μ] Z) ↔
        ∃ f : B → ℝ, Measurable f ∧ e ∘ X =ᵐ[μ] f ∘ (b ∘ X)) ∧
    (((fun ω => (r₁ ω, r₀ ω)) ⟂ᵢ[X, hX; μ] Z) →
      (∀ x, 0 < e x ∧ e x < 1) →
      ∀ (b : A → B) (hb : Measurable b),
        (X ⟂ᵢ[b ∘ X, hb.comp hX; μ] Z) →
        ((fun ω => (r₁ ω, r₀ ω)) ⟂ᵢ[b ∘ X, hb.comp hX; μ] Z) ∧
        (∀ᵐ s ∂Measure.map (b ∘ X) μ,
          0 < treatmentProbability μ Z (b ∘ X) true s ∧
          treatmentProbability μ Z (b ∘ X) true s < 1) ∧
        Integrable
          (fun s => treatmentMean μ Z (b ∘ X) r₁ true s -
            treatmentMean μ Z (b ∘ X) r₀ false s)
          (Measure.map (b ∘ X) μ) ∧
        ((fun s => treatmentMean μ Z (b ∘ X) r₁ true s -
          treatmentMean μ Z (b ∘ X) r₀ false s) =ᵐ[Measure.map (b ∘ X) μ]
          fun s => ∫ y : ℝ, y ∂condDistrib (fun ω => r₁ ω - r₀ ω) (b ∘ X) μ s) ∧
        (∫ s, treatmentMean μ Z (b ∘ X) r₁ true s -
          treatmentMean μ Z (b ∘ X) r₀ false s ∂Measure.map (b ∘ X) μ) =
          ∫ ω, r₁ ω - r₀ ω ∂μ)

end WantedExt.Biology.PropensityScoreWanted
