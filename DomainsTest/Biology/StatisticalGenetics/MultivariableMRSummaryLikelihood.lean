/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.GraphicalModels.LinearMediation
import Domains.Biology.StatisticalGenetics.MultivariableMRSummaryLikelihood
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

open Matrix WithLp MetaMathlibExt
open Domains.Biology.StatisticalGenetics.MultivariableMR

/- The two exposures and the outcome are distinct coordinates in equation (1). -/
example : summaryMean ![2, 3] ![5, 7] none = 31 ∧
    summaryMean ![2, 3] ![5, 7] (some 1) = 3 := by
  norm_num [summaryMean, dotProduct, Fin.sum_univ_two]

/- A zero design cannot identify an effect. -/
example : ¬ Function.Injective (fun b : Fin 1 → ℝ => fun j : Fin 2 =>
    summaryMean ((0 : Matrix (Fin 2) (Fin 1) ℝ) j) b) := by
  intro h
  have heq := h (a₁ := 0) (a₂ := 1) (by
    funext j t
    cases t <;> simp [summaryMean, dotProduct])
  exact zero_ne_one (congrFun heq 0)

/- Table 2: a positive total effect and a negative direct effect for a unit change. -/
open Cslib.MachineLearning.GraphicalModels.LinearMediation in
example (uM uY : ℝ) :
    let m : MediationModel := ⟨1 / 2, 3 / 10, -1 / 10⟩
    m.totalEffect 0 1 uM uY = 1 / 20 ∧ m.naturalDirectEffect 0 1 uM uY = -1 / 10 := by
  dsimp only
  rw [MediationModel.totalEffect_eq, MediationModel.naturalDirectEffect_eq]
  norm_num

private def unitErrors (ι : Type) [Fintype ι] [DecidableEq ι] : SamplingErrors ι where
  se _ := 1
  se_pos _ := zero_lt_one
  corr := 1
  corr_self _ := one_apply_eq _
  corr_posDef := Matrix.PosDef.one

private theorem unitErrors_covariance (ι : Type) [Fintype ι] [DecidableEq ι] :
    (unitErrors ι).covariance = 1 := by
  ext i j
  simp [SamplingErrors.covariance, unitErrors]

/- With one exposure and unit error variances, fixing the direct effect at one gives the
average of the exposure and outcome estimates as the GLS estimate of the latent association. -/
example (z : Fin 1 → Option (Fin 1) → ℝ) :
    profiledAssociations (fun _ => unitErrors _) z (fun _ => 1) 0 0 =
      (z 0 (some 0) + z 0 none) / 2 := by
  simp only [profiledAssociations, of_apply, unitErrors_covariance,
    MathlibExt.Probability.Statistics.GeneralizedLeastSquaresBridge.glsEstimator,
    MathlibExt.Probability.Statistics.GeneralizedLeastSquares.glsMatrix,
    inv_one, Matrix.mul_one, nuisanceDesign]
  rw [Matrix.inv_subsingleton]
  norm_num [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_option, Fin.sum_univ_one,
    Matrix.diagonal_mul, Ring.inverse_eq_inv, Function.swap]
  ring

private theorem pdfAtMean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (V : Matrix ι ι ℝ) :
    multivariateGaussianPDFReal μ V μ =
      ((Real.sqrt (2 * Real.pi)) ^ Fintype.card ι)⁻¹ * (Real.sqrt V.det)⁻¹ := by
  simp [multivariateGaussianPDFReal]

private def doubleErrors : SamplingErrors (Option (Fin 1)) where
  se _ := 2
  se_pos _ := by norm_num
  corr := 1
  corr_self _ := one_apply_eq _
  corr_posDef := Matrix.PosDef.one

private theorem doubleErrors_det : doubleErrors.covariance.det = 16 := by
  have h : doubleErrors.covariance = diagonal (fun _ : Option (Fin 1) => (4 : ℝ)) := by
    ext i j
    by_cases hij : i = j <;> norm_num [SamplingErrors.covariance, doubleErrors, hij]
  rw [h, det_diagonal]
  norm_num

/- Shared identity correlation but standard errors 1 for the first variant and 2 for the second:
doubling both errors in just one bivariate factor divides the product density at its mean by 4. -/
example (ξ : Matrix (Fin 2) (Fin 1) ℝ) (β : Fin 1 → ℝ) :
    summaryLikelihood ![unitErrors _, doubleErrors] (fun j => summaryMean (ξ j) β) ξ β =
      (1 / 4) * summaryLikelihood (fun _ => unitErrors _) (fun j => summaryMean (ξ j) β) ξ β := by
  simp only [summaryLikelihood, Fin.prod_univ_two, pdfAtMean, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, unitErrors_covariance, doubleErrors_det, det_one]
  rw [show Real.sqrt 16 = 4 by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]]
  norm_num
  ring

open scoped Kronecker

private noncomputable def halfLD : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 2; 1 / 2, 1]

private theorem halfLD_posDef : halfLD.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [halfLD]
  · intro x hx
    have hn : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h
      exact hx (by funext i; fin_cases i <;> simp [h.1, h.2])
    simp [halfLD, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rcases hn with h | h <;>
      nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]

/- Ordering by (variant, trait), the full correlation is LD ⊗ I. -/
private noncomputable def linkedPair : LinkedErrors 2 1 where
  toSamplingErrors := {
    se := fun _ => 1
    se_pos := fun _ => zero_lt_one
    corr := halfLD ⊗ₖ (1 : Matrix (Option (Fin 1)) (Option (Fin 1)) ℝ)
    corr_self := by
      rintro ⟨j, t⟩
      rw [kronecker_apply, one_apply_eq, mul_one]
      fin_cases j <;> norm_num [halfLD]
    corr_posDef := halfLD_posDef.kronecker Matrix.PosDef.one }
  ld := halfLD
  sameTrait j l t := by simp

private theorem linkedPair_det : linkedPair.toSamplingErrors.covariance.det = 9 / 16 := by
  have h : linkedPair.toSamplingErrors.covariance =
      halfLD ⊗ₖ (1 : Matrix (Option (Fin 1)) (Option (Fin 1)) ℝ) := by
    ext i j
    simp [SamplingErrors.covariance, linkedPair]
  rw [h, det_kronecker]
  norm_num [halfLD, Matrix.det_fin_two]

/- Two variants, each with an exposure and an outcome. Unit standard errors and same-trait LD
1/2 give two correlation blocks of determinant 3/4. At the shared mean the exponent vanishes;
the linked density therefore exceeds the independent product by the factor 4/3. -/
example (ξ : Matrix (Fin 2) (Fin 1) ℝ) (β : Fin 1 → ℝ) :
    linkedLikelihood linkedPair (fun p => summaryMean (ξ p.1) β p.2) ξ β =
      (4 / 3) * summaryLikelihood (fun _ => unitErrors _) (fun j => summaryMean (ξ j) β) ξ β := by
  have hs : Real.sqrt (9 / 16 : ℝ) = 3 / 4 := by
    rw [show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  simp only [linkedLikelihood, summaryLikelihood, Fin.prod_univ_two, pdfAtMean, linkedPair_det,
    unitErrors_covariance, det_one, hs]
  norm_num
  ring

/- Without variants the likelihood is the empty product; no effect is distinguished. -/
example {K : ℕ} (e : Fin 0 → SamplingErrors (Option (Fin K))) (z ξ β) :
    summaryLikelihood e z ξ β = 1 := by simp [summaryLikelihood]
