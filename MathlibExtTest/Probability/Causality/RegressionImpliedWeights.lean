/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Causality.RegressionImpliedWeights

open Matrix Finset MathlibExt.Probability.Causality.RegressionImpliedWeights

/-! Four units and one covariate: the treated units `0, 1` have covariates `0, 1`, the control
units `2, 3` have covariates `2, 3`. Then `X̄_t = 1/2`, `X̄_c = 5/2`, `X̄ = 3/2` and
`S_t = S_c = 1/2`, so the weights are `-1/2, 3/2` on the treated and `3/2, -1/2` on the controls. -/

private def S₀ : Finset (Fin 4) := {0, 1}

private noncomputable def X₀ : Fin 4 → Fin 1 → ℝ := fun i _ => ((i : ℕ) : ℝ)

private theorem S₀_compl : S₀ᶜ = {2, 3} := by decide

private theorem covariateMean_S₀ : covariateMean S₀ X₀ = fun _ => 1 / 2 := by
  ext j
  simp [covariateMean, S₀, X₀]

private theorem covariateMean_S₀_compl : covariateMean S₀ᶜ X₀ = fun _ => 5 / 2 := by
  ext j
  simp [covariateMean, S₀_compl, X₀]
  norm_num

private theorem covariateScatter_S₀ : covariateScatter S₀ X₀ = of fun _ _ => 1 / 2 := by
  ext a b
  rw [covariateScatter, covariateMean_S₀]
  simp [S₀, X₀, vecMulVec]
  norm_num

private theorem covariateScatter_S₀_compl : covariateScatter S₀ᶜ X₀ = of fun _ _ => 1 / 2 := by
  ext a b
  rw [covariateScatter, covariateMean_S₀_compl, S₀_compl]
  simp [X₀, vecMulVec]
  norm_num

private theorem pooledMean_X₀ : pooledMean X₀ = fun _ => 3 / 2 := by
  ext j
  simp [pooledMean, X₀, Fin.sum_univ_four]
  norm_num

private theorem covariateScatter_add : covariateScatter S₀ X₀ + covariateScatter S₀ᶜ X₀ = 1 := by
  rw [covariateScatter_S₀, covariateScatter_S₀_compl]
  ext a b
  fin_cases a
  fin_cases b
  norm_num

private theorem isUnit_half : IsUnit (of fun _ _ => (1 / 2 : ℝ) : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [isUnit_iff_isUnit_det, det_unique]
  norm_num

private theorem S₀_nonempty : S₀.Nonempty := ⟨0, by decide⟩

private theorem S₀_compl_nonempty : S₀ᶜ.Nonempty := ⟨2, by decide⟩

private theorem isUnit_covariateScatter_S₀ : IsUnit (covariateScatter S₀ X₀) := by
  rw [covariateScatter_S₀]
  exact isUnit_half

private theorem isUnit_covariateScatter_S₀_compl : IsUnit (covariateScatter S₀ᶜ X₀) := by
  rw [covariateScatter_S₀_compl]
  exact isUnit_half

-- The weights, computed from the definition of `uriWeight`.
example : uriWeight S₀ X₀ 0 = -1 / 2 := by
  rw [uriWeight, ite_eq_left (by decide), covariateScatter_add, inv_one, one_mulVec,
    covariateMean_S₀, pooledMean_X₀, S₀_compl]
  simp [X₀, dotProduct, S₀]
  norm_num

example : uriWeight S₀ X₀ 1 = 3 / 2 := by
  rw [uriWeight, ite_eq_left (by decide), covariateScatter_add, inv_one, one_mulVec,
    covariateMean_S₀, pooledMean_X₀, S₀_compl]
  simp [X₀, dotProduct, S₀]
  norm_num

example : uriWeight S₀ X₀ 2 = 3 / 2 := by
  rw [uriWeight, ite_eq_right (by decide), covariateScatter_add, inv_one, one_mulVec,
    covariateMean_S₀_compl, pooledMean_X₀, S₀_compl]
  simp [X₀, dotProduct, S₀]
  norm_num

example : uriWeight S₀ X₀ 3 = -1 / 2 := by
  rw [uriWeight, ite_eq_right (by decide), covariateScatter_add, inv_one, one_mulVec,
    covariateMean_S₀_compl, pooledMean_X₀, S₀_compl]
  simp [X₀, dotProduct, S₀]
  norm_num

private theorem inv_half :
    (of fun _ _ => (1 / 2 : ℝ) : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = of fun _ _ => 2 := by
  refine Matrix.inv_eq_right_inv ?_
  ext a b
  fin_cases a
  fin_cases b
  simp [Matrix.mul_apply]

-- The MRI weights at the profile `x = 0`: `1, 0` on the treated and `3, -2` on the controls.
example : mriWeight S₀ X₀ 0 0 = 1 := by
  rw [mriWeight, ite_eq_left (by decide), covariateScatter_S₀, covariateMean_S₀, inv_half]
  simp [X₀, dotProduct, mulVec, S₀]
  norm_num

example : mriWeight S₀ X₀ 0 3 = -2 := by
  rw [mriWeight, ite_eq_right (by decide), covariateScatter_S₀_compl, covariateMean_S₀_compl,
    inv_half, S₀_compl]
  simp [X₀, dotProduct, mulVec]
  norm_num

-- The profile `x* = S_c * (S_t + S_c)⁻¹ * X̄_t + S_t * (S_t + S_c)⁻¹ * X̄_c = 3/2`.
example : uriProfile S₀ X₀ = fun _ => 3 / 2 := by
  rw [uriProfile, covariateScatter_add, inv_one, Matrix.mul_one, Matrix.mul_one,
    covariateScatter_S₀, covariateScatter_S₀_compl, covariateMean_S₀, covariateMean_S₀_compl]
  ext j
  simp [mulVec, dotProduct]
  norm_num

/-! The outcomes `Y = (3, 5, 4, 1)`: the least squares fit is `μ = 15/4`, `β = -1/2`,
`τ = 1/2`, with residuals `∓5/4` and residual sum of squares `25/4`. -/

private noncomputable def Y₀ : Fin 4 → ℝ := ![3, 5, 4, 1]

example : uriRSS S₀ X₀ Y₀ (15 / 4, fun _ => -1 / 2, 1 / 2) = 25 / 4 := by
  simp [uriRSS, Fin.sum_univ_four, S₀, X₀, Y₀, dotProduct]
  norm_num

-- The hypotheses of `uniregression_implied_weights` hold for this design (non-vacuity), and the
-- theorem gives the least squares coefficient `1/2` of the treatment indicator for `Y₀`.
example (θ : ℝ × (Fin 1 → ℝ) × ℝ) (hθ : ∀ θ', uriRSS S₀ X₀ Y₀ θ ≤ uriRSS S₀ X₀ Y₀ θ') :
    θ.2.2 = 1 / 2 := by
  rw [(uniregression_implied_weights S₀ X₀ S₀_nonempty S₀_compl_nonempty
    isUnit_covariateScatter_S₀ isUnit_covariateScatter_S₀_compl).2.1 Y₀ θ hθ, S₀_compl]
  have hw (i : Fin 4) : uriWeight S₀ X₀ i = ![-1 / 2, 3 / 2, 3 / 2, -1 / 2] i := by
    fin_cases i
    · rw [uriWeight, ite_eq_left (by decide), covariateScatter_add, inv_one, one_mulVec,
        covariateMean_S₀, pooledMean_X₀, S₀_compl]
      simp [X₀, dotProduct, S₀]
      norm_num
    · rw [uriWeight, ite_eq_left (by decide), covariateScatter_add, inv_one, one_mulVec,
        covariateMean_S₀, pooledMean_X₀, S₀_compl]
      simp [X₀, dotProduct, S₀]
      norm_num
    · rw [uriWeight, ite_eq_right (by decide), covariateScatter_add, inv_one, one_mulVec,
        covariateMean_S₀_compl, pooledMean_X₀, S₀_compl]
      simp [X₀, dotProduct, S₀]
      norm_num
    · rw [uriWeight, ite_eq_right (by decide), covariateScatter_add, inv_one, one_mulVec,
        covariateMean_S₀_compl, pooledMean_X₀, S₀_compl]
      simp [X₀, dotProduct, S₀]
      norm_num
  simp only [hw]
  simp [S₀, Y₀]
  norm_num

-- The least squares fit exists and is unique for every outcome vector.
example (Y : Fin 4 → ℝ) : ∃! θ : ℝ × (Fin 1 → ℝ) × ℝ, ∀ θ', uriRSS S₀ X₀ Y θ ≤ uriRSS S₀ X₀ Y θ' :=
  (uniregression_implied_weights S₀ X₀ S₀_nonempty S₀_compl_nonempty
    isUnit_covariateScatter_S₀ isUnit_covariateScatter_S₀_compl).1 Y

-- The weights are not uniform here, as `X̄_t ≠ X̄_c`.
example : ¬ ((∀ i ∈ S₀, uriWeight S₀ X₀ i = 1 / (#S₀ : ℝ)) ∧
    ∀ i ∈ S₀ᶜ, uriWeight S₀ X₀ i = 1 / (#S₀ᶜ : ℝ)) := by
  rw [(uniregression_implied_weights S₀ X₀ S₀_nonempty S₀_compl_nonempty
    isUnit_covariateScatter_S₀ isUnit_covariateScatter_S₀_compl).2.2.2.2.1, covariateMean_S₀,
    covariateMean_S₀_compl]
  intro h
  have := congrFun h 0
  norm_num at this

/-! A balanced design: covariates `0, 2` in both groups, so `X̄_t = X̄_c = 1` and
`S_t = S_c = 2`, and every weight is `1/2`. -/

private noncomputable def X₁ : Fin 4 → Fin 1 → ℝ :=
  ![fun _ => 0, fun _ => 2, fun _ => 0, fun _ => 2]

private theorem covariateMean_X₁ : covariateMean S₀ X₁ = fun _ => 1 := by
  ext j
  simp [covariateMean, S₀, X₁]

private theorem covariateMean_X₁_compl : covariateMean S₀ᶜ X₁ = fun _ => 1 := by
  ext j
  simp [covariateMean, S₀_compl, X₁]

example : uriWeight S₀ X₁ 0 = 1 / 2 ∧ uriWeight S₀ X₁ 3 = 1 / 2 := by
  have hS : covariateScatter S₀ X₁ = of fun _ _ => 2 := by
    ext a b
    rw [covariateScatter, covariateMean_X₁]
    simp [S₀, X₁, vecMulVec]
    norm_num
  have hC : covariateScatter S₀ᶜ X₁ = of fun _ _ => 2 := by
    ext a b
    rw [covariateScatter, covariateMean_X₁_compl, S₀_compl]
    simp [X₁, vecMulVec]
    norm_num
  have hu : IsUnit (of fun _ _ => (2 : ℝ) : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [isUnit_iff_isUnit_det, det_unique]
    norm_num
  have h := ((uniregression_implied_weights S₀ X₁ S₀_nonempty S₀_compl_nonempty
    (hS ▸ hu) (hC ▸ hu)).2.2.2.2.1).2 (covariateMean_X₁.trans covariateMean_X₁_compl.symm)
  have hcard : (#S₀ : ℝ) = 2 := by simp [S₀]
  have hcardc : (#S₀ᶜ : ℝ) = 2 := by simp [S₀_compl]
  refine ⟨?_, ?_⟩
  · rw [h.1 0 (by decide), hcard]
  · rw [h.2 3 (by decide), hcardc]
