/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Attention.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Instances.Matrix

/-!
# Signature-mixture disease hazard with Gaussian-process loadings

The finite-age-grid specification of the model of Urbut et al. The output record `Laws`
collects the probability measures and conditional hazard obtained from the inputs by
`signatureMixtureDiseaseHazardWithGaussianProcessLoadings`. `CalibratedLatents` is the domain
of the conditional hazard and onset law: it retains precisely the latent realizations for
which the calibrated mixture is a probability at every individual, disease, and age.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Domains.Biology.Epidemiology.SignatureMixtureDiseaseHazard

abbrev GridVector (T : ℕ) := EuclideanSpace ℝ (Fin T)

abbrev LoadingLogits (N K T : ℕ) := Fin N → Fin K → GridVector T

abbrev DiseaseLogits (K D T : ℕ) := Fin K → Fin D → GridVector T

structure Parameters (N D K T P : ℕ) where
  calibration : ℝ
  reference : Fin K → ℝ
  covariate : Fin N → Fin P → ℝ
  prevalence : Fin D → Set.Ioo (0 : ℝ) 1
  association : Fin K → Fin D → ℝ
  effectSD : ℝ
  loadingAmplitude : ℝ
  loadingLength : {x : ℝ // 0 < x}
  diseaseAmplitude : ℝ
  diseaseLength : {x : ℝ // 0 < x}

variable {N D K T P : ℕ}

noncomputable def signatureWeights (loading : LoadingLogits N K T) (i : Fin N) (t : Fin T) :
    Fin K → ℝ :=
  Cslib.MachineLearning.softmax (fun k => loading i k t)

noncomputable def calibratedMixture (κ : ℝ) (loading : LoadingLogits N K T)
    (disease : DiseaseLogits K D T) (i : Fin N) (d : Fin D) (t : Fin T) : ℝ :=
  κ * ∑ k, signatureWeights loading i t k * Real.sigmoid (disease k d t)

def CalibratedLatents (N D K T : ℕ) (κ : ℝ) : Type :=
  {z : LoadingLogits N K T × DiseaseLogits K D T //
    ∀ i d t, calibratedMixture κ z.1 z.2 i d t ∈ Set.Icc 0 1}

structure Laws (N D K T P : ℕ) (κ : ℝ) where
  effectPrior : ProbabilityMeasure (Fin K → GridVector P)
  loadingPrior : (Fin K → GridVector P) → Fin N → Fin K → ProbabilityMeasure (GridVector T)
  diseasePrior : Fin K → Fin D → ProbabilityMeasure (GridVector T)
  conditionalHazard : CalibratedLatents N D K T κ → Fin N → Fin D → Fin T → unitInterval
  conditionalOnsets : CalibratedLatents N D K T κ → Fin N →
    ProbabilityMeasure (Fin D → Fin (T + 1))

noncomputable def ageCovariance (α ℓ : ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.of fun i j => α ^ 2 * Real.exp (-((i.val : ℝ) - (j.val : ℝ)) ^ 2 / (2 * ℓ ^ 2))

-- Expand the exponential of the product of the rescaled ages into a series of Gram matrices.
theorem ageCovariance_posSemidef (α ℓ : ℝ) (hℓ : ℓ ≠ 0) :
    (ageCovariance (T := T) α ℓ).PosSemidef := by
  let x (i : Fin T) : ℝ := (i.val : ℝ) / ℓ
  let w (i : Fin T) : ℝ := α * Real.exp (-(x i ^ 2) / 2)
  let v (n : ℕ) (i : Fin T) : ℝ := w i * x i ^ n
  let term (n : ℕ) : Matrix (Fin T) (Fin T) ℝ :=
    ((n.factorial : ℝ)⁻¹) • Matrix.vecMulVec (v n) (star (v n))
  have hsum : HasSum term (ageCovariance α ℓ : Matrix (Fin T) (Fin T) ℝ) := by
    change HasSum (fun n i j => term n i j) (fun i j => ageCovariance α ℓ i j)
    refine Pi.hasSum.2 fun i => Pi.hasSum.2 fun j => ?_
    have h := (NormedSpace.expSeries_div_hasSum_exp (x i * x j)).mul_left (w i * w j)
    rw [← Real.exp_eq_exp_ℝ] at h
    convert h using 1
    · ext n
      simp [term, v, Matrix.smul_apply, Matrix.vecMulVec_apply, mul_pow, div_eq_mul_inv]
      ring
    · have hexponent : -(x i ^ 2) / 2 + -(x j ^ 2) / 2 + x i * x j =
          -((i.val : ℝ) - (j.val : ℝ)) ^ 2 / (2 * ℓ ^ 2) := by
        dsimp [x]
        field_simp
        ring
      simp only [ageCovariance, Matrix.of_apply, w]
      rw [← hexponent, Real.exp_add, Real.exp_add]
      ring
  exact PosSemidef.of_hasSum hsum fun n =>
    (Matrix.posSemidef_vecMulVec_self_star (v n)).smul (by positivity)

noncomputable def gridCovariance (α : ℝ) (ℓ : {x : ℝ // 0 < x}) :
    {S : Matrix (Fin T) (Fin T) ℝ // S.PosSemidef} :=
  ⟨ageCovariance α ℓ, ageCovariance_posSemidef α ℓ (ne_of_gt ℓ.2)⟩

noncomputable def gaussian {m : ℕ} (mean : GridVector m)
    (covariance : {S : Matrix (Fin m) (Fin m) ℝ // S.PosSemidef}) :
    ProbabilityMeasure (GridVector m) :=
  ⟨multivariateGaussian mean covariance, inferInstance⟩

noncomputable def hazard {κ : ℝ} (z : CalibratedLatents N D K T κ)
    (i : Fin N) (d : Fin D) (t : Fin T) : unitInterval :=
  ⟨calibratedMixture κ z.val.1 z.val.2 i d t, z.property i d t⟩

def firstOnset (trials : Fin T → Bool) : Fin (T + 1) :=
  ((List.finRange T).find? trials).elim (Fin.last T) Fin.castSucc

noncomputable def diseaseOnsetLaw (prob : Fin T → unitInterval) :
    ProbabilityMeasure (Fin (T + 1)) :=
  ⟨(Measure.pi fun t => bernoulliMeasure true false (prob t)).map firstOnset, inferInstance⟩

/-- **Signature-mixture disease hazard with Gaussian-process loadings.** For `N` individuals,
`D` diseases, `K` signatures, `T` discrete ages and `P` covariates per individual, this
specification gives independent signature effect vectors `Γ_k ~ N(0, σ_γ² I)`. Given these
vectors, the loading-logit trajectory `λ_ik` on the age grid is Gaussian with constant mean
`r_k + ∑ p, Γ_k p * g_i p`, where `r_k` is the signature reference and `g_i` contains the
individual's polygenic scores, sex and genetic principal components. The signature–disease
logit trajectory `φ_kd` is Gaussian with constant mean `log(p_d / (1 - p_d)) + ψ_kd` at every
age, where `p_d` is the disease's baseline prevalence in `(0, 1)` and `ψ_kd` is the
time-independent association.
The two Gaussian-process covariances on the grid have their own amplitude `α` and positive
length scale `ℓ`, with entries `α² * exp (-(t-u)² / (2ℓ²))`. The age indices are zero-based;
shifting them all by one leaves their differences unchanged.

At a realized pair of logit arrays, the conditional first-onset probability for an individual
still at risk of disease `d` at age `t` is `κ * ∑ k, θ_ikt * sigmoid(φ_kdt)`, where
`θ_ikt` is the softmax of `λ_i·t` over the signatures and `sigmoid(x) = 1/(1+exp(-x))`.
The calibration `κ` is common to all indices. The conditional law takes realizations for which
this formula lies in `[0, 1]` at every index, without truncating the formula. Given the
loadings and disease logits, the law of the first onsets for each individual is the product
across diseases. Derived here: represent each disease's onset by the first success of
independent age-indexed Bernoulli trials with the specified hazard, with the final index
`T` denoting no onset on the grid.

Source: S. M. Urbut, Y. Ding, T. Nakao et al., *A Bayesian framework for longitudinal EHR and
genetic discovery*, Nature (2026), Methods overview, equations (1)–(4), and Methods, Mathematical
formulation, doi:10.1038/s41586-026-10780-5. This specification specializes the reference and
prevalence baselines to constants over age. -/
noncomputable def signatureMixtureDiseaseHazardWithGaussianProcessLoadings
    (p : Parameters N D K T P) : Laws N D K T P p.calibration where
  effectPrior := by
    let cov : {S : Matrix (Fin P) (Fin P) ℝ // S.PosSemidef} :=
      ⟨p.effectSD ^ 2 • 1, Matrix.PosSemidef.one.smul (sq_nonneg _)⟩
    let prior := gaussian 0 cov
    exact ⟨Measure.pi (fun _ : Fin K => (prior : Measure (GridVector P))), inferInstance⟩
  loadingPrior Γ i k := gaussian
    (WithLp.toLp 2 fun _ => p.reference k + ∑ j, Γ k j * p.covariate i j)
    (gridCovariance p.loadingAmplitude p.loadingLength)
  diseasePrior k d := gaussian
    (WithLp.toLp 2 fun _ =>
      Real.log ((p.prevalence d : ℝ) / (1 - (p.prevalence d : ℝ))) + p.association k d)
    (gridCovariance p.diseaseAmplitude p.diseaseLength)
  conditionalHazard := hazard
  conditionalOnsets z i :=
    ⟨Measure.pi (fun d => (diseaseOnsetLaw (hazard z i d) : Measure (Fin (T + 1)))),
      inferInstance⟩

end Domains.Biology.Epidemiology.SignatureMixtureDiseaseHazard
