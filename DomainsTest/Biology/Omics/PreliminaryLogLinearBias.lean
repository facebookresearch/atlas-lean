/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.PreliminaryLogLinearBias
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the common bias of preliminary log-linear estimators

Three samples with covariate values `0, 1, 2` (design rows `(1, x)`, intercept column `0`) and two
taxa. In the first example the log sampling fraction of the third sample is `3` higher, taxon `0`
is not differentially abundant and taxon `1` has log fold change `2`, with no error. Every
preliminary slope is then shifted by the same `3/2`. The second example uses arbitrary data and
checks the sandwich estimator entry by entry. -/

public section

namespace DomainsTest.Biology.Omics.PreliminaryLogLinearBias

open Matrix MeasureTheory MathlibExt.Probability.Statistics.LinearModel
open Domains.Biology.Omics.PreliminaryLogLinearBias
open scoped BigOperators NNReal

/-- The design matrix with rows `(1, 0)`, `(1, 1)`, `(1, 2)`. -/
noncomputable def X3 : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 1, 1; 1, 2]

theorem X3_intercept : ∀ i, X3 i 0 = 1 := by
  intro i; fin_cases i <;> simp [X3]

theorem gram_inv : (X3ᵀ * X3)⁻¹ = !![5 / 6, -1 / 2; -1 / 2, 1 / 2] := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [X3, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

theorem gram_isUnit : IsUnit (X3ᵀ * X3) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have h : (X3ᵀ * X3).det = 6 := by
    rw [Matrix.det_fin_two]
    simp [X3, Matrix.mul_apply, Fin.sum_univ_succ]
    norm_num
  rw [h]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

theorem olsMatrix_X3 :
    olsMatrix X3 = !![5 / 6, 1 / 3, -1 / 6; -1 / 2, 0, 1 / 2] := by
  rw [olsMatrix_eq, gram_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [X3, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

/-! ### Unequal sampling fractions shift every slope equally -/

/-- Log sampling fractions: the third sample is sequenced `3` units deeper. -/
noncomputable def s3 : Fin 3 → ℝ := ![0, 0, 3]
/-- Log sequencing efficiencies of the two taxa. -/
noncomputable def c3 : Fin 2 → ℝ := ![5, -1]
/-- Coefficients: taxon `0` is not differentially abundant, taxon `1` has slope `2`. -/
noncomputable def b3 : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![0, 2]]
/-- The centered log counts of the error-free model. -/
noncomputable def y3 : Fin 3 → Fin 2 → ℝ := sampleCenter (logCount X3 s3 c3 b3 0)

theorem y3_eq : y3 = ![![-1, -3], ![-1, -1], ![2, 4]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [y3, sampleCenter, meanCenter_apply, logCount, X3, s3, c3, b3, dotProduct,
      Fin.sum_univ_succ, Fintype.expect_eq_sum_div_card] <;> norm_num

theorem theta3_eq : meanCenter s3 = ![-1, -1, 2] := by
  ext i
  fin_cases i <;> simp [meanCenter_apply, s3, Fintype.expect_eq_sum_div_card, Fin.sum_univ_succ]
  norm_num

-- The centering identity with the explicit numbers.
example (i : Fin 3) (j : Fin 2) :
    y3 i j = meanCenter s3 i + X3 i ⬝ᵥ centeredCoef X3 0 b3 j + sampleCenter 0 i j :=
  sampleCenter_logCount X3 X3_intercept s3 c3 b3 0 i j

theorem centeredCoef3_eq : centeredCoef X3 0 b3 = ![![0, 0], ![-2, 2]] := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [centeredCoef, X3, b3, dotProduct, Fin.sum_univ_succ, Fintype.expect_eq_sum_div_card]
  norm_num

/-- The common shift `δ = (XᵀX)⁻¹Xᵀθ` is `(-3/2, 3/2)`: the sampling fraction rises with the
covariate. -/
theorem commonShift3_eq : commonShift X3 (meanCenter s3) = ![-3 / 2, 3 / 2] := by
  rw [commonShift, olsMatrix_X3, theta3_eq]
  ext k
  fin_cases k <;> simp [mulVec, dotProduct, Fin.sum_univ_succ] <;> norm_num

/-- The preliminary bias estimate `θ* = (I - P) ȳ`. -/
theorem prelimTheta3_eq : prelimTheta X3 y3 = ![1 / 2, -1, 1 / 2] := by
  rw [prelimTheta, residualMatrix, sub_mulVec, one_mulVec, ← mulVec_mulVec, olsMatrix_X3, y3_eq]
  ext i
  fin_cases i <;>
    simp [X3, dotProduct, Fin.sum_univ_succ, Fintype.expect_eq_sum_div_card] <;> norm_num

/-- Taxon `0` is not differentially abundant, yet its preliminary slope is `3/2`; taxon `1` has
slope `2`, and its preliminary slope is `7/2`. -/
theorem prelimBeta3_eq : prelimBeta X3 y3 = ![![-3 / 2, 3 / 2], ![-7 / 2, 7 / 2]] := by
  funext j
  rw [prelimBeta_eq_olsEstimator gram_isUnit, olsEstimator, olsMatrix_X3, y3_eq]
  fin_cases j <;> ext k <;> fin_cases k <;> simp [mulVec, dotProduct, Fin.sum_univ_succ] <;>
    norm_num

-- Both taxa are shifted by the same vector: `β_j* = β_j + δ` for each taxon.
example : ∀ j, prelimBeta X3 y3 j = centeredCoef X3 0 b3 j + commonShift X3 (meanCenter s3) := by
  intro j
  rw [prelimBeta3_eq, centeredCoef3_eq, commonShift3_eq]
  fin_cases j <;> ext k <;> fin_cases k <;> simp <;> norm_num

-- `θ* = θ - X δ`.
example : prelimTheta X3 y3 = meanCenter s3 - X3 *ᵥ commonShift X3 (meanCenter s3) := by
  rw [commonShift3_eq, prelimTheta3_eq, theta3_eq]
  ext i
  fin_cases i <;> simp [X3] <;> norm_num

-- The preliminary estimators are a fixed point, and the algorithm reaches it in one step.
example : IsAlternatingFixedPoint X3 y3 (prelimTheta X3 y3) (prelimBeta X3 y3) :=
  isAlternatingFixedPoint_prelim gram_isUnit y3

example : alternatingIterate X3 y3 5 = (![1 / 2, -1, 1 / 2], prelimBeta X3 y3) := by
  rw [alternatingIterate_succ gram_isUnit, prelimTheta3_eq]

-- The θ-update applied to the preliminary coefficients returns `θ*`, computed by hand.
example : thetaStep X3 y3 (prelimBeta X3 y3) = ![1 / 2, -1, 1 / 2] := by
  rw [prelimBeta3_eq, y3_eq]
  ext i
  fin_cases i <;>
    simp [thetaStep, X3, mulVec, dotProduct, Fin.sum_univ_succ, Fintype.expect_eq_sum_div_card] <;>
    norm_num

/-- Adding `X δ` to `θ*` moves every taxon's coefficients by `-δ`: here it recovers the true
centered coefficients, `0` for the null taxon and `(-2, 2)` for the other one. -/
theorem betaStep_add_commonShift (j : Fin 2) :
    betaStep X3 y3 (prelimTheta X3 y3 + X3 *ᵥ commonShift X3 (meanCenter s3)) j =
      prelimBeta X3 y3 j - commonShift X3 (meanCenter s3) ∧
    betaStep X3 y3 (prelimTheta X3 y3 + X3 *ᵥ commonShift X3 (meanCenter s3)) j =
      centeredCoef X3 0 b3 j := by
  refine ⟨betaStep_add_mulVec gram_isUnit _ _ _ _, ?_⟩
  rw [betaStep_add_mulVec gram_isUnit, centeredCoef3_eq, commonShift3_eq]
  change prelimBeta X3 y3 j - _ = _
  rw [prelimBeta3_eq]
  fin_cases j <;> ext k <;> fin_cases k <;> simp <;> norm_num

-- The shifted pair is again a fixed point, with explicit numbers for `γ = (1, 1)`.
example :
    IsAlternatingFixedPoint X3 y3 ![3 / 2, 1, 7 / 2] ![![-5 / 2, 1 / 2], ![-9 / 2, 5 / 2]] := by
  have h := isAlternatingFixedPoint_add_mulVec gram_isUnit
    (isAlternatingFixedPoint_prelim gram_isUnit y3) ![1, 1]
  rw [prelimTheta3_eq, prelimBeta3_eq] at h
  convert h using 1
  · ext i; fin_cases i <;> simp [X3] <;> norm_num
  · funext j; fin_cases j <;> ext k <;> fin_cases k <;> simp <;> norm_num

-- The classes of the two taxa for the slope: taxon `0` is null, taxon `1` increases.
example :
    taxonClass (centeredCoef X3 0 b3) 1 0 = 0 ∧ taxonClass (centeredCoef X3 0 b3) 1 1 = 2 := by
  rw [centeredCoef3_eq]
  constructor <;> simp [taxonClass]

-- For any probability measure and the zero error, the null taxon's slope has mean `δ₁ = 3/2`.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∫ ω, prelimBeta X3 (fun i j => meanCenter s3 i + (X3 *ᵥ centeredCoef X3 0 b3 j) i +
      (fun (_ : Ω) (_ : Fin 3) (_ : Fin 2) => (0 : ℝ)) ω i j) 0 1 ∂μ = 3 / 2 := by
  rw [(integral_prelim gram_isUnit (meanCenter s3) (centeredCoef X3 0 b3)
    (fun _ _ => integrable_const 0) (fun _ _ => by simp)).2 0 1, centeredCoef3_eq,
    commonShift3_eq]
  simp

-- The bias-corrected slope of the null taxon is zero.
example : correctedContrast (!![0, 1] : Matrix (Fin 1) (Fin 2) ℝ) (prelimBeta X3 y3 0)
    (commonShift X3 (meanCenter s3)) = 0 := by
  rw [prelimBeta3_eq, commonShift3_eq]
  ext a; fin_cases a; simp [correctedContrast, mulVec, dotProduct]

/-! ### The sandwich estimator on arbitrary data -/

/-- Centered log counts of arbitrary data: log counts `(1, 2)`, `(3, 3)`, `(2, 4)`. -/
noncomputable def y3b : Fin 3 → Fin 2 → ℝ :=
  sampleCenter ![![1, 2], ![3, 3], ![2, 4]]

theorem y3b_eq : y3b = ![![-1, -1], ![1, 0], ![0, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [y3b, sampleCenter, meanCenter_apply, Fintype.expect_eq_sum_div_card,
      Fin.sum_univ_succ] <;> norm_num

theorem prelimTheta3b_eq : prelimTheta X3 y3b = ![-1 / 4, 1 / 2, -1 / 4] := by
  rw [prelimTheta, residualMatrix, sub_mulVec, one_mulVec, ← mulVec_mulVec, olsMatrix_X3, y3b_eq]
  ext i
  fin_cases i <;>
    simp [X3, dotProduct, Fin.sum_univ_succ, Fintype.expect_eq_sum_div_card] <;> norm_num

theorem prelimBeta3b_eq : prelimBeta X3 y3b = ![![-1 / 2, 1 / 2], ![-1, 1]] := by
  funext j
  rw [prelimBeta_eq_olsEstimator gram_isUnit, olsEstimator, olsMatrix_X3, y3b_eq]
  fin_cases j <;> ext k <;> fin_cases k <;> simp [mulVec, dotProduct, Fin.sum_univ_succ] <;>
    norm_num

/-- The residuals of the two taxa are `±(-1/4, 1/2, -1/4)`, which is `(I - P)(y_j - ȳ)`. -/
theorem fitResidual3b_eq :
    fitResidual X3 y3b (prelimTheta X3 y3b) (prelimBeta X3 y3b) =
      ![![-1 / 4, 1 / 4], ![1 / 2, -1 / 2], ![-1 / 4, 1 / 4]] := by
  rw [prelimTheta3b_eq, prelimBeta3b_eq, y3b_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fitResidual, X3, dotProduct, Fin.sum_univ_succ] <;>
    norm_num

/-- The sandwich estimator of each taxon. -/
theorem sandwichEstimator3b_eq (j : Fin 2) :
    sandwichEstimator X3 y3b (prelimTheta X3 y3b) (prelimBeta X3 y3b) j =
      !![7 / 96, -1 / 32; -1 / 32, 1 / 32] := by
  have hw : (fun i => fitResidual X3 y3b (prelimTheta X3 y3b) (prelimBeta X3 y3b) i j ^ 2) =
      ![1 / 16, 1 / 4, 1 / 16] := by
    rw [fitResidual3b_eq]
    funext i
    fin_cases j <;> fin_cases i <;> simp <;> norm_num
  rw [sandwichEstimator, hw, sandwich_eq, olsMatrix_X3]
  ext a b'
  fin_cases a <;> fin_cases b' <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, vecMul_diagonal] <;> norm_num

-- It is positive semidefinite, as `sandwichEstimator_posSemidef` proves in general.
example : (!![7 / 96, -1 / 32; -1 / 32, 1 / 32] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  rw [← sandwichEstimator3b_eq 0]
  exact sandwichEstimator_posSemidef _ _ _ _ _

/-! ### The Gaussian mixture -/

/-- Mixture weights `1/2, 1/4, 1/4`. -/
noncomputable def weights : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
/-- Mixture variances `1, 2, 2`. -/
noncomputable def variances : Fin 3 → ℝ≥0 := ![1, 2, 2]

/-- A witness that the mixture parameter conditions are satisfiable. -/
theorem isMixtureParameter_witness : IsMixtureParameter weights (-1) 1 variances where
  weight_nonneg r := by fin_cases r <;> simp [weights]
  sum_weight := by simp [weights, Fin.sum_univ_succ]; norm_num
  decrease_neg := by norm_num
  increase_pos := by norm_num
  variance_ne_zero r := by fin_cases r <;> simp [variances]
  null_le_decrease := by simp [variances]
  null_le_increase := by simp [variances]

example (δk : ℝ) : ∫ x, mixtureDensity weights δk (-1) 1 variances x = 1 :=
  integral_mixtureDensity isMixtureParameter_witness δk

example (δk x : ℝ) : ∑ r, posteriorClass weights δk (-1) 1 variances x r = 1 :=
  (posteriorClass_nonneg_and_sum isMixtureParameter_witness δk x).2

-- The component means are `δ_k`, `δ_k + l₁` and `δ_k + l₂`.
example : mixtureMean (3 / 2) (-1) 1 = ![3 / 2, 1 / 2, 5 / 2] := by
  ext r; fin_cases r <;> simp [mixtureMean] <;> norm_num

end DomainsTest.Biology.Omics.PreliminaryLogLinearBias
