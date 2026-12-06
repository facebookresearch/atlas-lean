/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Causality.AugmentedIPW.MissingOutcomes
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

/-! # Double robustness of augmented inverse probability weighting -/

@[expose] public section

namespace WantedExt.Biology.AIPWDoubleRobustnessWanted

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open MathlibExt.Probability.Causality
open MissingOutcomes

/-- Average of the canonical missing-outcome score over the first `n` observations. -/
noncomputable def empiricalAIPW {Ω S : Type*} (R : Set Ω) (Y π m : Ω → ℝ)
    (W : ℕ → S → Ω) (n : ℕ) (s : S) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, aipwScore R id π m Y (W i s)

/-- Average of the canonical ATE score of the observed outcome over the first `n` observations. -/
noncomputable def empiricalAIPWATE {Ω S : Type*} (R : Set Ω) (Y₀ Y e m₀ m₁ : Ω → ℝ)
    (W : ℕ → S → Ω) (n : ℕ) (s : S) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
    aipwATEScore R id e m₀ m₁ (observed R Y₀ Y) (W i s)

/-- The AIPW population bias is the expectation of the product of the two nuisance errors,
and vanishes if either nuisance is correct. The score and the bias integrand are integrable
under the stated square-integrability and lower bounds on true and working propensities.

`G` is the covariate σ-algebra; for a measurable covariate `X`, take
`G = MeasurableSpace.comap X inferInstance`. The event-factorization hypothesis `hMAR`
expresses `R ⟂ Y | G` without imposing a standard Borel assumption on the sample space.
The true nuisances are the conditional expectations `μ[R.indicator 1 | G]` and `μ[Y | G]`.
Working nuisances on `Ω` represent their compositions with `X`.

The second clause gives consistency for fitted parametric models, including fitting on the
same sample: fitted parameters converge in probability to a limit with one correct nuisance,
fitted propensities have a uniform positive lower bound, and the working scores satisfy a
uniform law of large numbers. Continuity of the population score at the limiting parameter
is the explicit population-continuity regularity condition for parametric M-estimation.
The parameter space may be any metric model space, in particular a finite-dimensional one.
The third and fourth clauses state population double robustness and empirical consistency
for the average causal effect directly, under conditional exchangeability for each potential
outcome and overlap in both arms. Empirical ATE consistency assumes convergence of the fitted
models to a limit with either the correct propensity or both correct arm regressions,
uniform fitted bounds in both arms, population ATE-score continuity, and an ATE-score
uniform law of large numbers. Measurability and square-integrability of model regressions
make the population expectations and convergence-in-probability statements well-defined.

A positive lower bound on the working propensity is essential for integrability: for an
independent fair response coin, independent random-sign outcome and uniform covariate on
`(0, 1)`, the correct zero regression with working propensity `π(X) = X` gives a
nonintegrable score. These are population identities and asymptotic consistency claims;
they do not assert finite-sample unbiasedness with fitted nuisances.

Source: H. Bang and J. M. Robins, *Doubly robust estimation in missing data and causal
inference models*, Biometrics 61 (2005), 962–973,
https://doi.org/10.1111/j.1541-0420.2005.00377.x. -/
public theorem_wanted doubleRobustness {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G : MeasurableSpace Ω) (hG : G ≤ mΩ)
    (R : Set Ω) (hR : MeasurableSet[mΩ] R) (Y : Ω → ℝ) (hY : Measurable[mΩ] Y)
    (hY₂ : MemLp Y 2 μ)
    (hMAR : ∀ B : Set ℝ, MeasurableSet B →
      μ[(R ∩ Y ⁻¹' B).indicator (1 : Ω → ℝ) | G] =ᵐ[μ]
        μ[R.indicator (1 : Ω → ℝ) | G] * μ[(Y ⁻¹' B).indicator (1 : Ω → ℝ) | G])
    (δ : ℝ) (hδ : 0 < δ)
    (hOverlap : ∀ᵐ ω ∂μ, δ ≤ μ[R.indicator (1 : Ω → ℝ) | G] ω) :
    (∀ (π m : Ω → ℝ) (hπ : StronglyMeasurable[G] π)
        (hm : StronglyMeasurable[G] m) (hm₂ : MemLp m 2 μ)
        (ε : ℝ) (hε : 0 < ε) (hπLower : ∀ᵐ ω ∂μ, ε ≤ π ω),
      Integrable (aipwScore R id π m Y) μ ∧
      Integrable (fun ω => R.indicator Y ω / π ω -
        (R.indicator (1 : Ω → ℝ) ω - π ω) * m ω / π ω) μ ∧
      Integrable (fun ω => (μ[R.indicator (1 : Ω → ℝ) | G] ω - π ω) *
        (μ[Y | G] ω - m ω) / π ω) μ ∧
      (∀ᵐ ω ∂μ, aipwScore R id π m Y ω = R.indicator Y ω / π ω -
        (R.indicator (1 : Ω → ℝ) ω - π ω) * m ω / π ω) ∧
      (∫ ω, aipwScore R id π m Y ω ∂μ) - (∫ ω, Y ω ∂μ) =
        ∫ ω, (μ[R.indicator (1 : Ω → ℝ) | G] ω - π ω) *
          (μ[Y | G] ω - m ω) / π ω ∂μ ∧
      ((π =ᵐ[μ] μ[R.indicator (1 : Ω → ℝ) | G] ∨ m =ᵐ[μ] μ[Y | G]) →
        (∫ ω, aipwScore R id π m Y ω ∂μ) = ∫ ω, Y ω ∂μ)) ∧
    (∀ {S Θ : Type*} [MeasurableSpace S] [PseudoMetricSpace Θ]
        [MeasurableSpace Θ] [BorelSpace Θ] (ν : Measure S) [IsProbabilityMeasure ν]
        (W : ℕ → S → Ω) (hW : iIndepFun (m := fun _ => mΩ) W ν)
        (hLaw : ∀ i, @IdentDistrib S Ω Ω inferInstance mΩ mΩ (W i) id ν μ)
        (π m : Θ → Ω → ℝ)
        (hModels : ∀ θ, StronglyMeasurable[G] (π θ) ∧
          StronglyMeasurable[G] (m θ) ∧ MemLp (m θ) 2 μ ∧
          ∃ ε > 0, ∀ᵐ ω ∂μ, ε ≤ π θ ω)
        (θhat : ℕ → S → Θ) (θstar : Θ)
        (hFit : ∀ n, AEMeasurable (θhat n) ν)
        (hFitLimit : TendstoInMeasure ν θhat atTop (fun _ => θstar))
        (hCorrectLimit : π θstar =ᵐ[μ] μ[R.indicator (1 : Ω → ℝ) | G] ∨
          m θstar =ᵐ[μ] μ[Y | G])
        (ε : ℝ) (hε : 0 < ε)
        (hFittedLower : ∀ n, ∀ᵐ s ∂ν, ∀ᵐ ω ∂μ, ε ≤ π (θhat n s) ω)
        (hPopulationContinuous : ContinuousAt
          (fun θ => ∫ ω, aipwScore R id (π θ) (m θ) Y ω ∂μ) θstar)
        (hULLN : ∀ η : ℝ, 0 < η →
          Tendsto (fun n => ν {s | ∃ θ, η ≤
            |empiricalAIPW R Y (π θ) (m θ) W n s -
              ∫ ω, aipwScore R id (π θ) (m θ) Y ω ∂μ|}) atTop (𝓝 0))
        (hEstimator : ∀ n, AEMeasurable
          (fun s => empiricalAIPW R Y (π (θhat n s)) (m (θhat n s)) W n s) ν),
      TendstoInMeasure ν
        (fun n s => empiricalAIPW R Y (π (θhat n s)) (m (θhat n s)) W n s)
        atTop (fun _ => ∫ ω, Y ω ∂μ)) ∧
    (∀ (Y₀ : Ω → ℝ) (hY₀ : Measurable[mΩ] Y₀) (hY₀₂ : MemLp Y₀ 2 μ)
        (hMAR₀ : ∀ B : Set ℝ, MeasurableSet B →
          μ[(Rᶜ ∩ Y₀ ⁻¹' B).indicator (1 : Ω → ℝ) | G] =ᵐ[μ]
            μ[Rᶜ.indicator (1 : Ω → ℝ) | G] *
              μ[(Y₀ ⁻¹' B).indicator (1 : Ω → ℝ) | G])
        (hControlOverlap : ∀ᵐ ω ∂μ,
          δ ≤ 1 - μ[R.indicator (1 : Ω → ℝ) | G] ω)
        (e m₀ m₁ : Ω → ℝ) (he : StronglyMeasurable[G] e)
        (hm₀ : StronglyMeasurable[G] m₀) (hm₁ : StronglyMeasurable[G] m₁)
        (hm₀₂ : MemLp m₀ 2 μ) (hm₁₂ : MemLp m₁ 2 μ)
        (ε : ℝ) (hε : 0 < ε)
        (heBounds : ∀ᵐ ω ∂μ, ε ≤ e ω ∧ ε ≤ 1 - e ω),
      Integrable (aipwATEScore R id e m₀ m₁ (observed R Y₀ Y)) μ ∧
      ((e =ᵐ[μ] μ[R.indicator (1 : Ω → ℝ) | G] ∨
        (m₀ =ᵐ[μ] μ[Y₀ | G] ∧ m₁ =ᵐ[μ] μ[Y | G])) →
        (∫ ω, aipwATEScore R id e m₀ m₁ (observed R Y₀ Y) ω ∂μ) =
          ∫ ω, (Y ω - Y₀ ω) ∂μ)) ∧
    (∀ (Y₀ : Ω → ℝ) (hY₀ : Measurable[mΩ] Y₀) (hY₀₂ : MemLp Y₀ 2 μ)
        (hMAR₀ : ∀ B : Set ℝ, MeasurableSet B →
          μ[(Rᶜ ∩ Y₀ ⁻¹' B).indicator (1 : Ω → ℝ) | G] =ᵐ[μ]
            μ[Rᶜ.indicator (1 : Ω → ℝ) | G] *
              μ[(Y₀ ⁻¹' B).indicator (1 : Ω → ℝ) | G])
        (hControlOverlap : ∀ᵐ ω ∂μ,
          δ ≤ 1 - μ[R.indicator (1 : Ω → ℝ) | G] ω)
        {S Θ : Type*} [MeasurableSpace S] [PseudoMetricSpace Θ]
        [MeasurableSpace Θ] [BorelSpace Θ] (ν : Measure S) [IsProbabilityMeasure ν]
        (W : ℕ → S → Ω) (hW : iIndepFun (m := fun _ => mΩ) W ν)
        (hLaw : ∀ i, @IdentDistrib S Ω Ω inferInstance mΩ mΩ (W i) id ν μ)
        (e m₀ m₁ : Θ → Ω → ℝ)
        (hATEModels : ∀ θ, StronglyMeasurable[G] (e θ) ∧
          StronglyMeasurable[G] (m₀ θ) ∧ StronglyMeasurable[G] (m₁ θ) ∧
          MemLp (m₀ θ) 2 μ ∧ MemLp (m₁ θ) 2 μ ∧
          ∃ ε > 0, ∀ᵐ ω ∂μ, ε ≤ e θ ω ∧ ε ≤ 1 - e θ ω)
        (θhat : ℕ → S → Θ) (θstar : Θ)
        (hFit : ∀ n, AEMeasurable (θhat n) ν)
        (hFitLimit : TendstoInMeasure ν θhat atTop (fun _ => θstar))
        (hATECorrectLimit : e θstar =ᵐ[μ] μ[R.indicator (1 : Ω → ℝ) | G] ∨
          (m₀ θstar =ᵐ[μ] μ[Y₀ | G] ∧ m₁ θstar =ᵐ[μ] μ[Y | G]))
        (ε : ℝ) (hε : 0 < ε)
        (hATEFittedBounds : ∀ n, ∀ᵐ s ∂ν, ∀ᵐ ω ∂μ,
          ε ≤ e (θhat n s) ω ∧ ε ≤ 1 - e (θhat n s) ω)
        (hATEPopulationContinuous : ContinuousAt
          (fun θ => ∫ ω,
            aipwATEScore R id (e θ) (m₀ θ) (m₁ θ) (observed R Y₀ Y) ω ∂μ) θstar)
        (hATEULLN : ∀ η : ℝ, 0 < η →
          Tendsto (fun n => ν {s | ∃ θ, η ≤
            |empiricalAIPWATE R Y₀ Y (e θ) (m₀ θ) (m₁ θ) W n s -
              ∫ ω, aipwATEScore R id (e θ) (m₀ θ) (m₁ θ)
                (observed R Y₀ Y) ω ∂μ|}) atTop (𝓝 0))
        (hATEEstimator : ∀ n, AEMeasurable
          (fun s => empiricalAIPWATE R Y₀ Y (e (θhat n s))
            (m₀ (θhat n s)) (m₁ (θhat n s)) W n s) ν),
      TendstoInMeasure ν
        (fun n s => empiricalAIPWATE R Y₀ Y (e (θhat n s))
          (m₀ (θhat n s)) (m₁ (θhat n s)) W n s)
        atTop (fun _ => ∫ ω, (Y ω - Y₀ ω) ∂μ))

end WantedExt.Biology.AIPWDoubleRobustnessWanted
