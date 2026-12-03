/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.CorrelatedFixedEffectMetaAnalysis
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Tests for correlated fixed-effects meta-analysis -/

open Matrix MeasureTheory ProbabilityTheory WithLp
open scoped NNReal RealInnerProductSpace
open MetaMathlibExt (log_multivariateGaussianPDFReal multivariateGaussianPDFReal)
open MathlibExt.Probability.Statistics.MetaAnalysis

private def S : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 3]

private theorem hS : S.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [S, Matrix.conjTranspose_apply]
  · intro x hx
    rw [star_trivial]
    have hq : x ⬝ᵥ S *ᵥ x = (x 0) ^ 2 + (x 0 + x 1) ^ 2 + 2 * (x 1) ^ 2 := by
      norm_num [S, mulVec, dotProduct, Fin.sum_univ_two]
      ring
    rw [hq]
    by_cases h : x 1 = 0
    · have hx0 : x 0 ≠ 0 := by
        intro h0
        apply hx
        funext i
        fin_cases i <;> assumption
      nlinarith [sq_pos_of_ne_zero hx0, sq_nonneg (x 0 + x 1)]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]

private theorem inverse_S : S⁻¹ = !![3 / 5, -1 / 5; -1 / 5, 2 / 5] := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [S, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

-- Inverting S by hand gives raw weights 2/5 and 1/5, not the marginal precisions 1/2 and 1/3.
private theorem correlated_fixture (y : Fin 2 → ℝ) :
    correlatedFixedEffectSummary S hS y = (2 / 3 * y 0 + 1 / 3 * y 1, 5 / 3) := by
  rw [(correlatedFixedEffectSummary_eq_rowSums hS y).2, inverse_S]
  norm_num [mulVec, dotProduct, Fin.sum_univ_two]
  ring

example : correlatedFixedEffectSummary S hS ![1, 4] = (2, 5 / 3) := by
  rw [correlated_fixture]
  norm_num

-- The equal-weight competitor has the larger variance 7/4; the optimal weights sum to one.
example : let c : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    let e : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    ∑ i, c i = 1 ∧ c ⬝ᵥ S *ᵥ c = 5 / 3 ∧ e ⬝ᵥ S *ᵥ e = 7 / 4 ∧ (5 / 3 : ℝ) < 7 / 4 := by
  norm_num [S, mulVec, dotProduct, Fin.sum_univ_two]

-- The equality case in the variance bound rules out every other sum-one competitor.
example (c : Fin 2 → ℝ) (hc : ∑ i, c i = 1) (heq : c ⬝ᵥ S *ᵥ c = 5 / 3) :
    c = ![2 / 3, 1 / 3] := by
  have hmin : c ⬝ᵥ S *ᵥ c = (correlatedFixedEffectSummary S hS 0).2 := by
    rw [correlated_fixture]
    exact heq
  have hweights := (correlatedFixedEffectSummary_blue hS c hc).2.mp hmin
  rw [hweights, inverse_S]
  funext i
  fin_cases i <;> norm_num [one_dotProduct, mulVec, dotProduct, Fin.sum_univ_two]

-- Direct log-density comparison for y=(1,4) at b=2 and b=0, without the MLE or gap theorem.
example : let y : EuclideanSpace ℝ (Fin 2) := toLp 2 ![1, 4]
    Real.log (multivariateGaussianPDFReal (toLp 2 ![2, 2]) S y) -
      Real.log (multivariateGaussianPDFReal 0 S y) = 6 / 5 := by
  dsimp only
  rw [log_multivariateGaussianPDFReal _ hS, log_multivariateGaussianPDFReal _ hS, inverse_S]
  simp only [ofLp_sub, ofLp_zero]
  norm_num [mulVec, dotProduct, Fin.sum_univ_two]

-- A nonzero common mean tests centering as well as the Gaussian variance parameter.
private theorem fixture_gaussian (β : ℝ) :
    let ν := multivariateGaussian (toLp 2 (fun _ : Fin 2 => β)) S
    HasLaw (fun x => (correlatedFixedEffectSummary S hS (ofLp x)).1)
      (gaussianReal β (5 / 3)) ν := by
  let m : EuclideanSpace ℝ (Fin 2) := toLp 2 (fun _ => β)
  let ν := multivariateGaussian m S
  let w : EuclideanSpace ℝ (Fin 2) := toLp 2 ![2 / 3, 1 / 3]
  let L := innerSL ℝ w
  have hL (x : EuclideanSpace ℝ (Fin 2)) :
      L x = (correlatedFixedEffectSummary S hS (ofLp x)).1 := by
    rw [correlated_fixture, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp [w, star_trivial, dotProduct, Fin.sum_univ_two, mul_comm]
  have hmean : (∫ x, L x ∂ν) = β := by
    have hint : Integrable (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ν :=
      IsGaussian.integrable_id
    have he := L.integral_comp_comm hint
    simp only [id_eq] at he
    rw [he, integral_id_multivariateGaussian]
    simp [m, w, L, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_two]
    ring
  have hvar : Var[⇑L; ν] = 5 / 3 := by
    change Var[(fun x => ⟪w, x⟫); ν] = _
    rw [← covarianceBilin_self IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hS.posSemidef]
    norm_num [S, w, mulVec, dotProduct, Fin.sum_univ_two]
  have hlaw : HasLaw (⇑L) (gaussianReal β (5 / 3)) ν := by
    refine ⟨L.continuous.aemeasurable, ?_⟩
    rw [IsGaussian.map_eq_gaussianReal, hmean, hvar]
    congr 1
    apply NNReal.eq
    norm_num
  rw [show (⇑L) = (fun x => (correlatedFixedEffectSummary S hS (ofLp x)).1) from funext hL]
    at hlaw
  exact hlaw

-- Standardize the independently projected Gaussian, rather than using the estimator's null law.
example : let ν := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S
    HasLaw (fun x => (correlatedFixedEffectSummary S hS (ofLp x)).1 /
      √(correlatedFixedEffectSummary S hS 0).2) (gaussianReal 0 1) ν := by
  have hf := gaussianReal_const_mul (fixture_gaussian 0) (√(5 / 3 : ℝ))⁻¹
  let c := NNReal.mk ((√(5 / 3 : ℝ))⁻¹ ^ 2) (sq_nonneg _)
  have hscale : c * (5 / 3) = 1 := by
    apply NNReal.eq
    change (√(5 / 3 : ℝ))⁻¹ ^ 2 * ((↑((5 / 3 : ℝ≥0)) : ℝ)) = 1
    push_cast
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [mul_zero, hscale] at hf
  rw [correlated_fixture (0 : Fin 2 → ℝ)]
  simpa only [div_eq_inv_mul, show (fun _ : Fin 2 => (0 : ℝ)) = 0 from rfl, toLp_zero] using hf

-- Diagonal variances 1 and 4 give normalized precisions 4/5 and 1/5 respectively.
example : correlatedFixedEffectSummary (Matrix.diagonal ![(1 : ℝ), 4])
    (Matrix.posDef_diagonal_iff.mpr (by intro i; fin_cases i <;> norm_num)) ![1, 4] =
    (8 / 5, 4 / 5) := by
  have hInv : (Matrix.diagonal ![(1 : ℝ), 4])⁻¹ = Matrix.diagonal ![1, 1 / 4] := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> norm_num
  rw [(correlatedFixedEffectSummary_eq_rowSums _ _).2, hInv]
  norm_num [mulVec_diagonal, Fin.sum_univ_two]

-- With one study there is no pooling, and the variance is the original study variance.
example : correlatedFixedEffectSummary (Matrix.diagonal ![(4 : ℝ)])
    (Matrix.posDef_diagonal_iff.mpr (by intro i; fin_cases i; norm_num)) ![-3] = (-3, 4) := by
  rw [(correlatedFixedEffectSummary_eq_rowSums _ _).2, Matrix.inv_subsingleton]
  norm_num [mulVec_diagonal, Fin.sum_univ_one, Ring.inverse_eq_inv]

-- The working variances for S are 5/2 and 5. Compare their independent-study arithmetic.
example : ((∑ i, inverseVarianceWeights ![(5 / 2 : ℝ), 5] i * ![(1 : ℝ), 4] i),
    (∑ i, ((![5 / 2, 5] : Fin 2 → ℝ) i)⁻¹)⁻¹) = (2, 5 / 3) := by
  rw [sum_inverseVarianceWeights_mul]
  norm_num [Fin.sum_univ_two]

-- A zero precision row sum is also possible. The second study receives no weight.
example : let T : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 2]
    T⁻¹ *ᵥ (1 : Fin 2 → ℝ) = ![1, 0] := by
  intro T
  have hInv : T⁻¹ = !![2, -1; -1, 1] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [T, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  rw [hInv]
  funext i
  fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]

private noncomputable def T : Matrix (Fin 2) (Fin 2) ℝ := !![1, 3 / 2; 3 / 2, 4]

private theorem hT : T.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [T, Matrix.conjTranspose_apply]
  · intro x hx
    rw [star_trivial]
    have hq : x ⬝ᵥ T *ᵥ x = 4 * (x 1 + 3 / 8 * x 0) ^ 2 + 7 / 16 * (x 0) ^ 2 := by
      norm_num [T, mulVec, dotProduct, Fin.sum_univ_two]
      ring
    rw [hq]
    by_cases h : x 0 = 0
    · have hx1 : x 1 ≠ 0 := by
        intro h1
        exact hx (funext fun i => by fin_cases i <;> assumption)
      simpa [h] using mul_pos (show (0 : ℝ) < 4 by norm_num) (sq_pos_of_ne_zero hx1)
    · exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos (by norm_num) (sq_pos_of_ne_zero h))

-- With negative weight on the second study, the estimate can lie outside the observations.
example : correlatedFixedEffectSummary T hT ![1, 4] = (1 / 4, 7 / 8) := by
  have hcalc : T *ᵥ ![10 / 7, -2 / 7] = (1 : Fin 2 → ℝ) := by
    funext i
    fin_cases i <;> norm_num [T, mulVec, dotProduct, Fin.sum_univ_two]
  have hw : T⁻¹ *ᵥ (1 : Fin 2 → ℝ) = ![10 / 7, -2 / 7] := by
    rw [← hcalc, mulVec_mulVec, Matrix.nonsing_inv_mul _ hT.det_pos.ne'.isUnit, one_mulVec]
  rw [(correlatedFixedEffectSummary_eq_rowSums hT _).2, hw]
  norm_num [Fin.sum_univ_two]

-- Positive definiteness of a zero-dimensional identity does not make an empty summary valid.
private theorem emptyIdentity_posDef : (1 : Matrix (Fin 0) (Fin 0) ℝ).PosDef := Matrix.PosDef.one

#check_failure correlatedFixedEffectSummary _ emptyIdentity_posDef 0

-- Public API client: a null law for actual observations with the joint correlated Gaussian law.
example {α : Type*} [MeasurableSpace α] {μ : Measure α} {Y : α → EuclideanSpace ℝ (Fin 2)}
    (hY : HasLaw Y (multivariateGaussian 0 S) μ) :
    HasLaw (fun a => (correlatedFixedEffectSummary S hS (ofLp (Y a))).1 / √(5 / 3 : ℝ))
      (gaussianReal 0 1) μ := by
  have h := hasLaw_correlatedFixedEffectSummary_null hS hY
  simpa only [correlated_fixture (0 : Fin 2 → ℝ)] using h
