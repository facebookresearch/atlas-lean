/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.GaussianDensity
public import Mathlib.Probability.Kernel.CondDistrib

/-! # Posterior number of causal variants at a locus -/

@[expose] public section

namespace WantedExt.Biology.PosteriorCausalVariantCountWanted

open MeasureTheory ProbabilityTheory Matrix WithLp MetaMathlibExt

/-- Number of causal variants in a binary configuration. -/
def causalCount {m : ℕ} (C : Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun i => C i = true).card

/-- Independent, possibly annotation-dependent causal probabilities. -/
def configurationPrior {m : ℕ} (γ : Fin m → ℝ) (C : Fin m → Bool) : ℝ :=
  ∏ i, if C i then γ i else 1 - γ i

/-- Conditional covariance of the normalized effects; noncausal effects have zero variance. -/
def effectCovariance {m : ℕ} (σ : ℝ) (C : Fin m → Bool) : Matrix (Fin m) (Fin m) ℝ :=
  diagonal fun i => if C i then σ ^ 2 else 0

/-- Covariance of the marginal association statistics after integrating out causal effects. -/
def associationCovariance {m : ℕ} (ld : Matrix (Fin m) (Fin m) ℝ) (σ : ℝ)
    (C : Fin m → Bool) : Matrix (Fin m) (Fin m) ℝ :=
  ld + ld * effectCovariance σ C * ld

/-- The joint observation model has mean `ld * Λ`, including effects transmitted through LD. -/
noncomputable def observationLaw {m : ℕ} (ld : Matrix (Fin m) (Fin m) ℝ)
    (Λ : EuclideanSpace ℝ (Fin m)) : Measure (EuclideanSpace ℝ (Fin m)) :=
  multivariateGaussian (toEuclideanCLM (𝕜 := ℝ) ld Λ) ld

/-- Draw effects from their configuration prior and independent observation noise, then form
`S = ld * Λ + ε`. The latent Gaussian measure may have singular covariance. -/
noncomputable def configurationLaw {m : ℕ} (ld : Matrix (Fin m) (Fin m) ℝ) (σ : ℝ)
    (C : Fin m → Bool) : Measure (EuclideanSpace ℝ (Fin m)) :=
  ((multivariateGaussian 0 (effectCovariance σ C)).prod (multivariateGaussian 0 ld)).map
    fun p => toEuclideanCLM (𝕜 := ℝ) ld p.1 + p.2

/-- Configuration likelihood, reusing the multivariate Gaussian density. -/
noncomputable def configurationLikelihood {m : ℕ} (ld : Matrix (Fin m) (Fin m) ℝ)
    (σ : ℝ) (C : Fin m → Bool) (S : EuclideanSpace ℝ (Fin m)) : ℝ :=
  multivariateGaussianPDFReal 0 (associationCovariance ld σ C) S

/-- Evidence summed over every binary configuration, including the empty configuration. -/
noncomputable def evidence {m : ℕ} (ld : Matrix (Fin m) (Fin m) ℝ) (σ : ℝ)
    (γ : Fin m → ℝ) (S : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ C : Fin m → Bool, configurationLikelihood ld σ C S * configurationPrior γ C

/-- The hierarchical joint law of configuration and observed association statistics. -/
noncomputable def jointLaw {m : ℕ} (ld : Matrix (Fin m) (Fin m) ℝ) (σ : ℝ)
    (γ : Fin m → ℝ) : Measure ((Fin m → Bool) × EuclideanSpace ℝ (Fin m)) :=
  ∑ C : Fin m → Bool, (configurationPrior γ C).toNNReal •
    (configurationLaw ld σ C).map (fun S => (C, S))

/-- The conditional distribution of configurations given the observed scores in `jointLaw`. -/
noncomputable def configurationPosterior {m : ℕ} (ld : Matrix (Fin m) (Fin m) ℝ)
    (σ : ℝ) (γ : Fin m → ℝ) : Kernel (EuclideanSpace ℝ (Fin m)) (Fin m → Bool) := by
  haveI : IsFiniteMeasure (jointLaw ld σ γ) := by
    unfold jointLaw configurationLaw
    infer_instance
  exact condDistrib Prod.fst Prod.snd (jointLaw ld σ γ)

/-- The posterior mass of exactly `k` causal variants. -/
noncomputable def countPosterior {m : ℕ} (ld : Matrix (Fin m) (Fin m) ℝ) (σ : ℝ)
    (γ : Fin m → ℝ) (S : EuclideanSpace ℝ (Fin m)) (k : ℕ) : ℝ :=
  ((configurationPosterior ld σ γ S) {C | causalCount C = k}).toReal

/-- Rank factor supported on a bijective enumeration of the causal indices. -/
def causalU {m k : ℕ} (σ : ℝ) (C : Fin m → Bool)
    (α : Fin k ≃ {i : Fin m // C i = true}) : Matrix (Fin m) (Fin k) ℝ :=
  fun i a => if i = (α a).val then σ else 0

/-- The LD rows corresponding to the causal indices, scaled by the effect standard deviation. -/
def causalV {m k : ℕ} (ld : Matrix (Fin m) (Fin m) ℝ) (σ : ℝ) (C : Fin m → Bool)
    (α : Fin k ≃ {i : Fin m // C i = true}) : Matrix (Fin k) (Fin m) ℝ :=
  fun a j => σ * ld (α a).val j

/-- **Configuration likelihood and posterior causal-variant count at a locus, as a statement.**
Under the exact Gaussian approximation
`S | Λ ~ N(ld * Λ, ld)` and `Λ | C ~ N(0, σ² diag(C))`, integrating effects yields the
configuration likelihood with covariance `ld + ld * effectCovariance σ C * ld`. Independent causal
probabilities in `[0, 1]` give the posterior count by summing likelihood times prior and dividing
by positive evidence. Constant `γ` is the common-probability prior. The LD matrix is positive
definite with unit diagonal; no positivity assumption on `σ` or on individual configuration
probabilities is needed. All binary configurations, including the empty one, enter the evidence.

The posterior is Mathlib's regular conditional distribution, so its identification holds for
Lebesgue-almost every score vector; versions can differ on null sets. Its masses normalize, and
counts above `m` have zero mass. Allelic heterogeneity is measured by the posterior event of at
least two causal variants, without choosing a threshold for “large”. Marginal means equal their
own effects exactly when the off-diagonal LD contribution vanishes: two effects of one with LD
one-half give marginal mean three-halves.

The likelihood refinement uses each causal index exactly once, including the zero-dimensional
empty case. Its inverse order is `(I + UV)⁻¹ ld⁻¹`, correcting the reversed order in Equation 9.
The resulting computational-cost discussion is context, not a formal algorithm cost bound.

Source: F. Hormozdiari, A. Zhu, G. Kichaev et al., “Widespread allelic heterogeneity in complex
traits”, American Journal of Human Genetics 100 (2017), 789–802, Material and Methods,
Equations 1–18, https://doi.org/10.1016/j.ajhg.2017.04.005. -/
public theorem_wanted posteriorCausalVariantCount {m : ℕ}
    (ld : Matrix (Fin m) (Fin m) ℝ) (hld : ld.PosDef) (hdiag : ∀ i, ld i i = 1)
    (σ : ℝ) (γ : Fin m → ℝ) (hγ : ∀ i, 0 ≤ γ i ∧ γ i ≤ 1) :
    (∀ (Λ : EuclideanSpace ℝ (Fin m)) (c : Fin m),
      (observationLaw ld Λ).map (fun S => S c) =
        gaussianReal ((ld *ᵥ ofLp Λ) c) 1 ∧
      ((ld *ᵥ ofLp Λ) c = Λ c ↔
        ∑ j ∈ Finset.univ.erase c, ld c j * Λ j = 0)) ∧
    (∀ C : Fin m → Bool, (effectCovariance σ C).PosSemidef ∧
      (∀ i : Fin m, C i = false →
        ∀ᵐ Λ ∂multivariateGaussian 0 (effectCovariance σ C), Λ i = 0) ∧
      (associationCovariance ld σ C).PosDef ∧
      configurationLaw ld σ C = multivariateGaussian 0 (associationCovariance ld σ C) ∧
      configurationLaw ld σ C = volume.withDensity
        (fun S => ENNReal.ofReal (configurationLikelihood ld σ C S))) ∧
    (∀ C : Fin m → Bool, 0 ≤ configurationPrior γ C) ∧
    (∑ C : Fin m → Bool, configurationPrior γ C) = 1 ∧
    IsProbabilityMeasure (jointLaw ld σ γ) ∧
    (∀ S : EuclideanSpace ℝ (Fin m), 0 < evidence ld σ γ S) ∧
    (∀ᵐ S ∂(volume : Measure (EuclideanSpace ℝ (Fin m))),
      (∀ k : ℕ, countPosterior ld σ γ S k =
        (∑ C ∈ Finset.univ.filter (fun C : Fin m → Bool => causalCount C = k),
          configurationLikelihood ld σ C S * configurationPrior γ C) / evidence ld σ γ S) ∧
      (∀ k : ℕ, 0 ≤ countPosterior ld σ γ S k ∧ countPosterior ld σ γ S k ≤ 1) ∧
      (∑ k ∈ Finset.range (m + 1), countPosterior ld σ γ S k) = 1 ∧
      (∀ k : ℕ, m < k → countPosterior ld σ γ S k = 0) ∧
      ((configurationPosterior ld σ γ S) {C | 2 ≤ causalCount C}).toReal =
        (∑ C ∈ Finset.univ.filter (fun C : Fin m → Bool => 2 ≤ causalCount C),
          configurationLikelihood ld σ C S * configurationPrior γ C) / evidence ld σ γ S) ∧
    (∀ (C : Fin m → Bool) (k : ℕ) (α : Fin k ≃ {i : Fin m // C i = true}),
      let U := causalU σ C α
      let V := causalV ld σ C α
      let A := associationCovariance ld σ C
      k = causalCount C ∧
      effectCovariance σ C * ld = U * V ∧
      A = ld * (1 + U * V) ∧
      A⁻¹ = (1 + U * V)⁻¹ * ld⁻¹ ∧
      (1 + U * V)⁻¹ = 1 - U * (1 + V * U)⁻¹ * V ∧
      A.det = ld.det * (1 + V * U).det ∧
      ∀ S : EuclideanSpace ℝ (Fin m),
        ofLp S ⬝ᵥ A⁻¹ *ᵥ ofLp S =
          ofLp S ⬝ᵥ ((1 + U * V)⁻¹ * ld⁻¹) *ᵥ ofLp S)

end WantedExt.Biology.PosteriorCausalVariantCountWanted
