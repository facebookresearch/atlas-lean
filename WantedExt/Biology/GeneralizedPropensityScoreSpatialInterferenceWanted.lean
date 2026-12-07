/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

namespace WantedExt.Biology.GeneralizedPropensityScoreSpatialInterferenceWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Direct exposure and the kernel-weighted integral over other locations.
`F` is a measurable space of exposure fields, with evaluation map `field`. -/
noncomputable def spatialExposure {D F : Type*} [MetricSpace D] [MeasurableSpace D]
    (ν : Measure D) (kernel : ℝ → ℝ) (field : F → D → ℝ) (s : D)
    (a : F) : ℝ × ℝ :=
  (field a s, ∫ t in {t | t ≠ s}, kernel (dist s t) * field a t ∂ν)

/-- Balancing, a common conditional-mean version, and uniqueness of the two
regression slopes after adjustment for a score. The mean version is evaluated
at any fixed exposure pair for potential outcomes and at the realized pair
for observed outcomes. -/
def ScoreIdentifies {Ω S : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace S] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Ω → ℝ × ℝ) (potential : (ℝ × ℝ) → Ω → ℝ) (Y : Ω → ℝ)
    (β₀ δ₁ δ₂ : ℝ) (score : Ω → S) (hscore : Measurable score) : Prop :=
  (∀ a, CondIndepFun (MeasurableSpace.comap score inferInstance)
    hscore.comap_le (potential a) E μ) ∧
  ∃ mean : S × (ℝ × ℝ) → ℝ, Measurable mean ∧
    (∀ a, μ[potential a | MeasurableSpace.comap score inferInstance] =ᵐ[μ]
      fun ω => mean (score ω, a)) ∧
    (μ[Y | MeasurableSpace.comap (fun ω => (score ω, E ω)) inferInstance] =ᵐ[μ]
      fun ω => mean (score ω, E ω)) ∧
    (∃ adjustment : S → ℝ, Measurable adjustment ∧
      ∀ g a, mean (g, a) = β₀ + δ₁ * a.1 + δ₂ * a.2 + adjustment g) ∧
    (∀ (b₁ b₂ : ℝ) (adjustment : S → ℝ), Measurable adjustment →
      (μ[Y | MeasurableSpace.comap (fun ω => (score ω, E ω)) inferInstance] =ᵐ[μ]
        fun ω => β₀ + b₁ * (E ω).1 + b₂ * (E ω).2 + adjustment (score ω)) →
      b₁ = δ₁ ∧ b₂ = δ₂)

/-- **Generalized propensity score under spatial interference.**
For each location, potential outcomes factor through direct exposure and the
spillover integral. Under full-field unconfoundedness, positivity, consistency,
and the additive outcome model with error independent of the joint exposure
and covariate fields, the whole conditional exposure density balances each
potential outcome and identifies its conditional mean and both regression
slopes. An injectively indexed finite-dimensional density family also gives
these conclusions with its parameter vector as the score.

The entire density function is represented by its induced measure
`volume.withDensity (density s x)`, with the measurable structure on measures.
This retains the whole exposure law and identifies densities only up to
Lebesgue-null sets; it never evaluates a density at the observed exposure.
`hdensity` ties this representation to the regular conditional distribution.
Positivity is overlap with the marginal exposure law, almost everywhere in
covariates. The integral formulation allows general spatial domains and also
weighted sums by choosing counting measure.

Measurability and finite first moments make the conditional means meaningful;
`hspill` requires the defining spatial integral to exist. `ScoreIdentifies`
states a common measurable mean version at every fixed exposure pair and for
the observed joint conditioning, rather than conditioning on a null singleton.
The error need not have mean zero: its constant mean enters the adjustment.
The parameter refinement uses its conditional-law representation directly and
makes no claim about a measurable inverse of the density parametrization.

Source: A. Giffin, B. J. Reich, S. Yang et al., "Generalized propensity score
approach to causal inference with spatial interference", Biometrics (2022),
https://doi.org/10.1111/biom.13745, assumptions 1–5, equations (1)–(3),
Theorem 1 and Corollary 1. -/
public theorem_wanted generalizedPropensityScore_spatialInterference
    {Ω D F C : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MetricSpace D] [MeasurableSpace D] [MeasurableSpace F] [MeasurableSpace C]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure D)
    (kernel : ℝ → ℝ) (hkernel : Measurable kernel)
    (hkernel_bounds : ∀ d : ℝ, 0 ≤ d → 0 ≤ kernel d ∧ kernel d ≤ 1)
    (field : F → D → ℝ) (A : Ω → F) (X : Ω → C)
    (hA : Measurable A) (hX : Measurable X)
    (hexposure : ∀ s, Measurable (spatialExposure ν kernel field s))
    (hspill : ∀ s, ∀ᵐ ω ∂μ,
      IntegrableOn (fun t => kernel (dist s t) * field (A ω) t) {t | t ≠ s} ν)
    (fieldPotential : D → F → Ω → ℝ)
    (potential : D → (ℝ × ℝ) → Ω → ℝ) (Y : D → Ω → ℝ)
    (hfactor : ∀ s a ω,
      fieldPotential s a ω = potential s (spatialExposure ν kernel field s a) ω)
    (hpotential : ∀ s a, Measurable (potential s a))
    (hY : ∀ s, Integrable (Y s) μ)
    (hunconfounded : ∀ s a, CondIndepFun
      (MeasurableSpace.comap X inferInstance) hX.comap_le (potential s a) A μ)
    (density : D → C → (ℝ × ℝ) → ℝ≥0∞)
    (hmeas_density : ∀ s, Measurable (density s).uncurry)
    (hdensity : ∀ s, ∀ᵐ x ∂μ.map X,
      condDistrib (fun ω => spatialExposure ν kernel field s (A ω)) X μ x =
        volume.withDensity (density s x))
    (hpositive : ∀ s, ∀ᵐ x ∂μ.map X,
      ∀ᵐ a ∂μ.map (fun ω => spatialExposure ν kernel field s (A ω)),
        0 < density s x a)
    (hconsistency : ∀ s, ∀ᵐ ω ∂μ,
      Y s ω = potential s (spatialExposure ν kernel field s (A ω)) ω)
    (β₀ δ₁ δ₂ : ℝ) (h : C → D → ℝ) (error : D → Ω → ℝ)
    (hh : ∀ s, Measurable (fun x => h x s))
    (hh_integrable : ∀ s, Integrable (fun ω => h (X ω) s) μ)
    (herror : ∀ s, Integrable (error s) μ)
    (herror_indep : ∀ s, IndepFun (error s) (fun ω => (A ω, X ω)) μ)
    (hmodel : ∀ s, ∀ᵐ ω ∂μ, ∀ a : ℝ × ℝ,
      potential s a ω = β₀ + δ₁ * a.1 + δ₂ * a.2 + h (X ω) s + error s ω) :
    (∀ s, ScoreIdentifies μ
      (fun ω => spatialExposure ν kernel field s (A ω)) (potential s) (Y s)
      β₀ δ₁ δ₂ (fun ω => volume.withDensity (density s (X ω)))
      ((measurable_withDensity (hmeas_density s)).comp hX)) ∧
    (∀ (r : ℕ) (parameter : D → C → Fin r → ℝ)
      (family : (Fin r → ℝ) → (ℝ × ℝ) → ℝ≥0∞),
      (∀ s, Measurable (parameter s)) → Measurable family.uncurry →
      (∀ θ, ∫⁻ a, family θ a ∂volume = 1) → Function.Injective family →
      (∀ s, ∀ᵐ x ∂μ.map X,
        condDistrib (fun ω => spatialExposure ν kernel field s (A ω)) X μ x =
          volume.withDensity (family (parameter s x))) →
      ∀ s (hparameter : Measurable (parameter s)), ScoreIdentifies μ
        (fun ω => spatialExposure ν kernel field s (A ω)) (potential s) (Y s)
        β₀ δ₁ δ₂ (fun ω => parameter s (X ω)) (hparameter.comp hX))

end WantedExt.Biology.GeneralizedPropensityScoreSpatialInterferenceWanted
