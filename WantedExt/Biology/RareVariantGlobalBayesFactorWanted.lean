/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Data.Matrix.Mul

@[expose] public section

namespace WantedExt.Biology.RareVariantGlobalBayesFactorWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- Intercept, covariate coefficients, and variant coefficients. -/
abbrev Parameters (p k : ℕ) := (ℝ × (Fin k → ℝ)) × (Fin p → ℝ)

/-- Independent binary observations under the subset-specific logistic regression. -/
noncomputable def logisticLikelihood (p n k : ℕ)
    (x : Fin n → Fin p → Fin 3) (z : Fin n → Fin k → ℝ) (y : Fin n → Bool)
    (γ : Finset (Fin p)) (θ : Parameters p k) : ℝ :=
  ∏ i, let q := Real.sigmoid (θ.1.1 + ∑ l, z i l * θ.1.2 l +
    ∑ j ∈ γ, (x i j).val * θ.2 j)
    if y i then q else 1 - q

/-- The inverse-gamma variance law, conditioned on a bounded positive interval. -/
noncomputable def variancePrior (shape rate lower upper : ℝ) : Measure ℝ :=
  cond (Measure.map (fun t : ℝ => t⁻¹) (gammaMeasure shape rate))
    (Set.Icc lower upper)

/-- Given the shared variance, included coefficients are independent centered Gaussians;
excluded coefficients vanish. -/
noncomputable def gaussianCoefficientPrior (p : ℕ) (γ : Finset (Fin p))
    (σ2 : ℝ) : Measure (Fin p → ℝ) :=
  Measure.pi fun j => if j ∈ γ then gaussianReal 0 σ2.toNNReal else Measure.dirac 0

/-- The Gaussian covariate prior, including the intercept as the constant covariate. -/
noncomputable def gaussianCovariatePrior (k : ℕ) (σ2 : ℝ) :
    Measure (ℝ × (Fin k → ℝ)) :=
  (gaussianReal 0 σ2.toNNReal).prod (Measure.pi fun _ : Fin k => gaussianReal 0 σ2.toNNReal)

/-- Draw one latent variance shared by the covariate and included variant coefficients. -/
noncomputable def parameterPrior (p k : ℕ) (shape rate lower upper : ℝ)
    (γ : Finset (Fin p)) : Measure (Parameters p k) :=
  (variancePrior shape rate lower upper).bind fun σ2 =>
    (gaussianCovariatePrior k σ2).prod (gaussianCoefficientPrior p γ σ2)

/-- The independent variant-inclusion prior on subsets. -/
noncomputable def modelWeight (p : ℕ) (r : Fin p → ℝ) (γ : Finset (Fin p)) : ℝ :=
  ∏ j, if j ∈ γ then r j else 1 - r j

/-- The model prior conditional on at least one included variant. -/
noncomputable def alternativeWeight (p : ℕ) (r : Fin p → ℝ)
    (γ : Finset (Fin p)) : ℝ :=
  if γ = ∅ then 0 else modelWeight p r γ / (1 - modelWeight p r ∅)

/-- Joint law of the model label and its parameters under the alternative. -/
noncomputable def alternativePrior (p k : ℕ) (w : Finset (Fin p) → ℝ)
    (μ : Finset (Fin p) → Measure (Parameters p k)) :
    Measure (Finset (Fin p) × Parameters p k) :=
  ∑ γ, ENNReal.ofReal (w γ) • (Measure.dirac γ).prod (μ γ)

/-- Marginal likelihood of one logistic model, integrating out its parameters. -/
noncomputable def modelEvidence (p n k : ℕ)
    (x : Fin n → Fin p → Fin 3) (z : Fin n → Fin k → ℝ) (y : Fin n → Bool)
    (μ : Finset (Fin p) → Measure (Parameters p k))
    (γ : Finset (Fin p)) : ℝ :=
  ∫ θ, logisticLikelihood p n k x z y γ θ ∂μ γ

/-- Marginal likelihood under the nonempty-model alternative. -/
noncomputable def alternativeEvidence (p n k : ℕ)
    (x : Fin n → Fin p → Fin 3) (z : Fin n → Fin k → ℝ) (y : Fin n → Bool)
    (w : Finset (Fin p) → ℝ) (μ : Finset (Fin p) → Measure (Parameters p k)) : ℝ :=
  ∫ s, logisticLikelihood p n k x z y s.1 s.2
    ∂alternativePrior p k w μ

/-- Prior on the hypothesis, model label, and regression parameters. `false` is the null. -/
noncomputable def hypothesisPrior (p k : ℕ) (w : Finset (Fin p) → ℝ)
    (μ : Finset (Fin p) → Measure (Parameters p k)) (π₀ : ℝ) :
    Measure (Bool × (Finset (Fin p) × Parameters p k)) :=
  ENNReal.ofReal π₀ • (Measure.dirac false).prod
    ((Measure.dirac ∅).prod (μ ∅)) +
  ENNReal.ofReal (1 - π₀) • (Measure.dirac true).prod
    (alternativePrior p k w μ)

/-- Posterior mass of the alternative, obtained by likelihood weighting the joint prior. -/
noncomputable def alternativePosterior (p n k : ℕ)
    (x : Fin n → Fin p → Fin 3) (z : Fin n → Fin k → ℝ) (y : Fin n → Bool)
    (w : Finset (Fin p) → ℝ) (μ : Finset (Fin p) → Measure (Parameters p k)) (π₀ : ℝ) : ℝ :=
  (∫ s, if s.1 then logisticLikelihood p n k x z y s.2.1 s.2.2 else 0
    ∂hypothesisPrior p k w μ π₀) /
  (∫ s, logisticLikelihood p n k x z y s.2.1 s.2.2
    ∂hypothesisPrior p k w μ π₀)

/-- Expected number of included variants before conditioning on the alternative. -/
noncomputable def expectedModelSize (p : ℕ) (r : Fin p → ℝ) : ℝ :=
  ∑ γ : Finset (Fin p), modelWeight p r γ * γ.card

/-- Conditional prior covariance of the coefficients selected by `γ`. -/
noncomputable def coefficientCovariance (p : ℕ) (γ : Finset (Fin p)) (σ2 : ℝ) :
    Matrix γ γ ℝ :=
  fun i j => covariance (fun β => β i.val) (fun β => β j.val)
    (gaussianCoefficientPrior p γ σ2)

/-- Prior covariance after integrating out the one shared latent variance. -/
noncomputable def marginalCoefficientCovariance (p k : ℕ) (shape rate lower upper : ℝ)
    (γ : Finset (Fin p)) : Matrix γ γ ℝ :=
  fun i j => covariance (fun θ => θ.2 i.val) (fun θ => θ.2 j.val)
    (parameterPrior p k shape rate lower upper γ)

/-- **Global Bayes factor for rare-variant association.** For the independent-observation
logistic model with minor-allele counts in `{0,1,2}`, arbitrary proper parameter priors,
and a conditional prior `w` on nonempty variant subsets, the alternative is their mixture.
Its evidence divided by the empty-model evidence equals the
conditional-prior-weighted sum of individual model Bayes factors. Likelihood weighting the
joint hypothesis prior gives posterior alternative probability
`(1 - π₀) BF / (π₀ + (1 - π₀) BF)`.

The source-specific `parameterPrior` draws one shared latent variance from an inverse-gamma
law truncated to `[lower, upper]`, with `0 < lower < upper`. Given this variance, included
variant coefficients are independent centered Gaussians and excluded coefficients are zero.
The Gaussian covariate block includes the intercept as the constant covariate and uses the
same shared variance, implementing the source's equal α/β variance convention. Independence
is conditional on the shared variance; marginal independence is not asserted. Conditional
variant covariance is `σ2 • 1`, so each eigenvalue witnessed by a nonzero eigenvector equals
`σ2` and lies in the truncation interval. Marginal covariance eigenvalues also stay in this
interval after integrating out the shared variance.

Independent inclusion probabilities are antitone in minor allele frequency, favoring rare
variants. Their sum is the expected unconditioned model size. Controlling model-size growth
is a prior-design rationale requiring further conditions, rather than an asymptotic bound
asserted here.

Positive shape and rate, a positive nondegenerate truncation interval, nonzero alternative
prior mass, proper parameter priors, and `π₀ ∈ [0,1]` make the construction probabilistically
meaningful. Positivity of both evidences and of the posterior denominator is included.
The source-specific Bayes-factor and posterior identities specialize the generic identities
to `μ γ = parameterPrior p k shape rate lower upper γ` and `w γ = alternativeWeight p r γ`.

Source: F. Liang and M. Xiong, *Bayesian detection of causal rare variants under posterior
consistency*, PLoS ONE 8(7):e69633 (2013), equations 1–4 and Methods (priors, Bayes factor
estimation, rare variant detection), https://doi.org/10.1371/journal.pone.0069633. -/
public theorem_wanted globalBayesFactor_eq_mixture_and_posterior
    (p n k : ℕ) (x : Fin n → Fin p → Fin 3) (z : Fin n → Fin k → ℝ)
    (y : Fin n → Bool) (μ : Finset (Fin p) → Measure (Parameters p k))
    (hμ : ∀ γ, IsProbabilityMeasure (μ γ)) (w : Finset (Fin p) → ℝ)
    (hw : ∀ γ, 0 ≤ w γ) (hwnull : w ∅ = 0) (hwsum : ∑ γ, w γ = 1)
    (shape rate lower upper π₀ : ℝ)
    (hshape : 0 < shape) (hrate : 0 < rate) (hlower : 0 < lower)
    (hinterval : lower < upper) (hπ₀ : π₀ ∈ Set.Icc (0 : ℝ) 1)
    (maf : (q : ℕ) → Fin q → ℝ) (inclusion : ℕ → ℝ → ℝ)
    (hmaf : ∀ q j, maf q j ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hinclusion : ∀ q t, t ∈ Set.Icc (0 : ℝ) (1 / 2) →
      inclusion q t ∈ Set.Icc (0 : ℝ) 1)
    (hrare : ∀ q, AntitoneOn (inclusion q) (Set.Icc (0 : ℝ) (1 / 2)))
    (hH₁ : 0 < 1 - modelWeight p (fun j => inclusion p (maf p j)) ∅) :
    let r := fun j => inclusion p (maf p j)
    let m₀ := modelEvidence p n k x z y μ ∅
    let m₁ := alternativeEvidence p n k x z y w μ
    let BF := m₁ / m₀
    0 < m₀ ∧ 0 < m₁ ∧ 0 < π₀ * m₀ + (1 - π₀) * m₁ ∧
    BF = ∑ γ ∈ (Finset.univ : Finset (Finset (Fin p))).filter (fun γ => γ ≠ ∅),
      w γ * (modelEvidence p n k x z y μ γ / m₀) ∧
    alternativePosterior p n k x z y w μ π₀ =
      (1 - π₀) * BF / (π₀ + (1 - π₀) * BF) ∧
    (∀ γ, IsProbabilityMeasure (parameterPrior p k shape rate lower upper γ)) ∧
    (∀ γ, 0 ≤ alternativeWeight p r γ) ∧ (∑ γ, alternativeWeight p r γ = 1) ∧
    (variancePrior shape rate lower upper) (Set.Icc lower upper) = 1 ∧
    (∀ (γ : Finset (Fin p)) (σ2 : ℝ), σ2 ∈ Set.Icc lower upper →
      coefficientCovariance p γ σ2 = σ2 • (1 : Matrix γ γ ℝ) ∧
      ∀ (eig : ℝ) (v : γ → ℝ), v ≠ 0 →
        Matrix.mulVec (coefficientCovariance p γ σ2) v = eig • v →
        eig = σ2 ∧ eig ∈ Set.Icc lower upper) ∧
    (∀ (γ : Finset (Fin p)) (eig : ℝ) (v : γ → ℝ), v ≠ 0 →
      Matrix.mulVec (marginalCoefficientCovariance p k shape rate lower upper γ) v =
        eig • v → eig ∈ Set.Icc lower upper) ∧
    (∀ q, ∑ γ : Finset (Fin q),
      modelWeight q (fun j => inclusion q (maf q j)) γ = 1) ∧
    (∀ q (s t : Finset (Fin q)), Disjoint s t →
      (∑ γ ∈ (Finset.univ : Finset (Finset (Fin q))).filter
          (fun γ => s ⊆ γ ∧ Disjoint t γ),
        modelWeight q (fun j => inclusion q (maf q j)) γ) =
      (∏ j ∈ s, inclusion q (maf q j)) * (∏ j ∈ t, (1 - inclusion q (maf q j)))) ∧
    (∀ q (i j : Fin q), maf q i ≤ maf q j →
      (∑ γ ∈ (Finset.univ : Finset (Finset (Fin q))).filter (fun γ => j ∈ γ),
        modelWeight q (fun l => inclusion q (maf q l)) γ) ≤
      ∑ γ ∈ (Finset.univ : Finset (Finset (Fin q))).filter (fun γ => i ∈ γ),
        modelWeight q (fun l => inclusion q (maf q l)) γ) ∧
    (∀ q, expectedModelSize q (fun j => inclusion q (maf q j)) =
      ∑ j, inclusion q (maf q j)) ∧
    (let μrare := parameterPrior p k shape rate lower upper
     let wrare := alternativeWeight p r
     let mrare₀ := modelEvidence p n k x z y μrare ∅
     let mrare₁ := alternativeEvidence p n k x z y wrare μrare
     let BFrare := mrare₁ / mrare₀
     BFrare = ∑ γ ∈ (Finset.univ : Finset (Finset (Fin p))).filter (fun γ => γ ≠ ∅),
       wrare γ * (modelEvidence p n k x z y μrare γ / mrare₀) ∧
     alternativePosterior p n k x z y wrare μrare π₀ =
       (1 - π₀) * BFrare / (π₀ + (1 - π₀) * BFrare))

end WantedExt.Biology.RareVariantGlobalBayesFactorWanted
