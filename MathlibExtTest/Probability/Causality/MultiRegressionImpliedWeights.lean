/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Causality.MultiRegressionImpliedWeights

open Matrix Finset MathlibExt.Probability.Causality.RegressionImpliedWeights

/-! Six units and one covariate: the treated units `0, 1, 2` have covariates `0, 1, 2` and
outcomes `1, 3, 2`; the control units `3, 4, 5` have covariates `1, 2, 3` and outcomes `2, 0, 1`.
Then `X̄_t = 1`, `X̄_c = 2`, `X̄ = 3/2` and `S_t = S_c = 2`. The treated least squares fit is
`m̂₁(x) = 3/2 + x/2` and the control fit is `m̂₀(x) = 2 - x/2`; their residuals are
`-1/2, 1, -1/2` and `1/2, -1, 1/2`, not all zero. -/

private def S₀ : Finset (Fin 6) := {0, 1, 2}

private noncomputable def X₀ : Fin 6 → Fin 1 → ℝ := fun i _ => ![0, 1, 2, 1, 2, 3] i

private noncomputable def Y₀ : Fin 6 → ℝ := ![1, 3, 2, 2, 0, 1]

private theorem S₀_compl : S₀ᶜ = {3, 4, 5} := by decide

private theorem S₀_nonempty : S₀.Nonempty := ⟨0, by decide⟩

private theorem S₀_compl_nonempty : S₀ᶜ.Nonempty := ⟨3, by decide⟩

private theorem covariateMean_S₀ : covariateMean S₀ X₀ = fun _ => 1 := by
  ext j
  simp [covariateMean, S₀, X₀]
  norm_num

private theorem covariateMean_S₀_compl : covariateMean S₀ᶜ X₀ = fun _ => 2 := by
  ext j
  simp [covariateMean, S₀_compl, X₀]
  norm_num

private theorem covariateScatter_S₀ : covariateScatter S₀ X₀ = of fun _ _ => 2 := by
  ext a b
  rw [covariateScatter, covariateMean_S₀]
  simp [S₀, X₀, vecMulVec]
  norm_num

private theorem covariateScatter_S₀_compl : covariateScatter S₀ᶜ X₀ = of fun _ _ => 2 := by
  ext a b
  rw [covariateScatter, covariateMean_S₀_compl, S₀_compl]
  simp [X₀, vecMulVec]
  norm_num

private theorem pooledMean_X₀ : pooledMean X₀ = fun _ => 3 / 2 := by
  ext j
  simp [pooledMean, X₀, Fin.sum_univ_six]
  norm_num

private theorem isUnit_two : IsUnit (of fun _ _ => (2 : ℝ) : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [isUnit_iff_isUnit_det, det_unique]
  norm_num

private theorem inv_two :
    (of fun _ _ => (2 : ℝ) : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = of fun _ _ => 1 / 2 := by
  refine Matrix.inv_eq_right_inv ?_
  ext a b
  fin_cases a
  fin_cases b
  simp [Matrix.mul_apply]

private theorem isUnit_covariateScatter_S₀ : IsUnit (covariateScatter S₀ X₀) := by
  rw [covariateScatter_S₀]
  exact isUnit_two

private theorem isUnit_covariateScatter_S₀_compl : IsUnit (covariateScatter S₀ᶜ X₀) := by
  rw [covariateScatter_S₀_compl]
  exact isUnit_two

-- The MRI weights at a profile `a`, from the definition of `mriWeight`:
-- `1/3 + (X i - 1) * (a - 1) / 2` on the treated units and `1/3 + (X i - 2) * (a - 2) / 2` on the
-- control units.
private theorem mriWeight_X₀ (a : ℝ) (i : Fin 6) :
    mriWeight S₀ X₀ (fun _ => a) i = if i ∈ S₀ then 1 / 3 + (X₀ i 0 - 1) * (a - 1) / 2
      else 1 / 3 + (X₀ i 0 - 2) * (a - 2) / 2 := by
  by_cases hi : i ∈ S₀
  · rw [mriWeight, ite_eq_left hi, ite_eq_left hi, covariateScatter_S₀, inv_two, covariateMean_S₀]
    simp [dotProduct, mulVec, S₀]
    ring
  · rw [mriWeight, ite_eq_right hi, ite_eq_right hi, covariateScatter_S₀_compl, inv_two,
      covariateMean_S₀_compl, S₀_compl]
    simp [dotProduct, mulVec]
    ring

-- The weights at `X̄ = 3/2`: `1/12, 1/3, 7/12` on the treated and `7/12, 1/3, 1/12` on the
-- controls.
example :
    mriWeight S₀ X₀ (pooledMean X₀) 0 = 1 / 12 ∧ mriWeight S₀ X₀ (pooledMean X₀) 5 = 1 / 12 := by
  rw [pooledMean_X₀, mriWeight_X₀, mriWeight_X₀]
  simp [S₀, X₀]
  norm_num

/-! The least squares fits, from the normal equations. -/

private noncomputable def θt : ℝ × (Fin 1 → ℝ) := (3 / 2, fun _ => 1 / 2)

private noncomputable def θc : ℝ × (Fin 1 → ℝ) := (2, fun _ => -1 / 2)

-- The treated residual sum of squares at the treated fit.
example : mriRSS S₀ X₀ Y₀ θt = 3 / 2 := by
  simp [mriRSS, S₀, X₀, Y₀, θt, dotProduct]
  norm_num

-- The fits solve the normal equations of their groups, so they minimize the residual sums of
-- squares.
private theorem θt_min : ∀ θ', mriRSS S₀ X₀ Y₀ θt ≤ mriRSS S₀ X₀ Y₀ θ' :=
  forall_mriRSS_le_of_normal X₀ Y₀ (by simp [S₀, X₀, Y₀, θt, dotProduct]; norm_num)
    (by ext j; simp [S₀, X₀, Y₀, θt, dotProduct]; norm_num)

private theorem θc_min : ∀ θ', mriRSS S₀ᶜ X₀ Y₀ θc ≤ mriRSS S₀ᶜ X₀ Y₀ θ' :=
  forall_mriRSS_le_of_normal X₀ Y₀ (by rw [S₀_compl]; simp [X₀, Y₀, θc, dotProduct]; norm_num)
    (by rw [S₀_compl]; ext j; simp [X₀, Y₀, θc, dotProduct]; norm_num)

-- The fits are the only minimizers: `multiregression_implied_weights` applies, as its hypotheses
-- hold for this design.
example (θ : ℝ × (Fin 1 → ℝ)) (hθ : ∀ θ', mriRSS S₀ X₀ Y₀ θ ≤ mriRSS S₀ X₀ Y₀ θ') : θ = θt :=
  (((multiregression_implied_weights S₀ X₀ S₀_nonempty S₀_compl_nonempty
    isUnit_covariateScatter_S₀ isUnit_covariateScatter_S₀_compl).1 Y₀).1).unique hθ θt_min

/-! Each estimator, computed from the fits and from the weights. -/

-- Average treatment effect:
-- `n⁻¹ * ∑ᵢ (m̂₁(X i) - m̂₀(X i)) = 1 = ∑_{i ∈ S} w_i(X̄) * Y i - ∑_{i ∈ Sᶜ} w_i(X̄) * Y i`.
example : (Fintype.card (Fin 6) : ℝ)⁻¹ * ∑ i, (θt.1 + θt.2 ⬝ᵥ X₀ i - (θc.1 + θc.2 ⬝ᵥ X₀ i)) = 1 ∧
    ∑ i ∈ S₀, mriWeight S₀ X₀ (pooledMean X₀) i * Y₀ i -
      ∑ i ∈ S₀ᶜ, mriWeight S₀ X₀ (pooledMean X₀) i * Y₀ i = 1 := by
  refine ⟨?_, ?_⟩
  · simp [Fin.sum_univ_six, X₀, θt, θc, dotProduct]
    norm_num
  · rw [pooledMean_X₀, S₀_compl]
    simp only [mriWeight_X₀]
    simp [S₀, X₀, Y₀]
    norm_num

example : (Fintype.card (Fin 6) : ℝ)⁻¹ * ∑ i, (θt.1 + θt.2 ⬝ᵥ X₀ i - (θc.1 + θc.2 ⬝ᵥ X₀ i)) =
    ∑ i ∈ S₀, mriWeight S₀ X₀ (pooledMean X₀) i * Y₀ i -
      ∑ i ∈ S₀ᶜ, mriWeight S₀ X₀ (pooledMean X₀) i * Y₀ i :=
  ((multiregression_implied_weights S₀ X₀ S₀_nonempty S₀_compl_nonempty
    isUnit_covariateScatter_S₀ isUnit_covariateScatter_S₀_compl).2.1 Y₀ θt θc θt_min θc_min).1

-- Average treatment effect on the treated: both averages over the treated units are `1/2`, and
-- so is `Ȳ_t - ∑_Sᶜ w_i(X̄_t) Y i = 2 - 3/2`.
example : (#S₀ : ℝ)⁻¹ * ∑ i ∈ S₀, (θt.1 + θt.2 ⬝ᵥ X₀ i - (θc.1 + θc.2 ⬝ᵥ X₀ i)) = 1 / 2 ∧
    (#S₀ : ℝ)⁻¹ * ∑ i ∈ S₀, (Y₀ i - (θc.1 + θc.2 ⬝ᵥ X₀ i)) = 1 / 2 ∧
    (#S₀ : ℝ)⁻¹ * ∑ i ∈ S₀, Y₀ i -
      ∑ i ∈ S₀ᶜ, mriWeight S₀ X₀ (covariateMean S₀ X₀) i * Y₀ i = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [S₀, X₀, θt, θc, dotProduct]
    norm_num
  · simp [S₀, X₀, Y₀, θc, dotProduct]
    norm_num
  · rw [covariateMean_S₀, S₀_compl]
    simp only [mriWeight_X₀]
    simp [S₀, X₀, Y₀]
    norm_num

example : (#S₀ : ℝ)⁻¹ * ∑ i ∈ S₀, (θt.1 + θt.2 ⬝ᵥ X₀ i - (θc.1 + θc.2 ⬝ᵥ X₀ i)) =
      (#S₀ : ℝ)⁻¹ * ∑ i ∈ S₀, Y₀ i - ∑ i ∈ S₀ᶜ, mriWeight S₀ X₀ (covariateMean S₀ X₀) i * Y₀ i ∧
    (#S₀ : ℝ)⁻¹ * ∑ i ∈ S₀, (Y₀ i - (θc.1 + θc.2 ⬝ᵥ X₀ i)) =
      (#S₀ : ℝ)⁻¹ * ∑ i ∈ S₀, Y₀ i - ∑ i ∈ S₀ᶜ, mriWeight S₀ X₀ (covariateMean S₀ X₀) i * Y₀ i :=
  have h := (multiregression_implied_weights S₀ X₀ S₀_nonempty S₀_compl_nonempty
    isUnit_covariateScatter_S₀ isUnit_covariateScatter_S₀_compl).2.1 Y₀ θt θc θt_min θc_min
  ⟨h.2.1, h.2.2.1⟩

-- Conditional average treatment effect at `x* = 0`: `m̂₁(0) - m̂₀(0) = -1/2`, and the weights at
-- `0` are `5/6, 1/3, -1/6` on the treated and `4/3, 1/3, -2/3` on the controls.
example : θt.1 + θt.2 ⬝ᵥ 0 - (θc.1 + θc.2 ⬝ᵥ 0) = -1 / 2 ∧
    ∑ i ∈ S₀, mriWeight S₀ X₀ 0 i * Y₀ i - ∑ i ∈ S₀ᶜ, mriWeight S₀ X₀ 0 i * Y₀ i = -1 / 2 := by
  refine ⟨?_, ?_⟩
  · simp [θt, θc]
    norm_num
  · rw [show (0 : Fin 1 → ℝ) = fun _ => 0 from rfl, S₀_compl]
    simp only [mriWeight_X₀]
    simp [S₀, X₀, Y₀]
    norm_num

example : θt.1 + θt.2 ⬝ᵥ 0 - (θc.1 + θc.2 ⬝ᵥ 0) =
    ∑ i ∈ S₀, mriWeight S₀ X₀ 0 i * Y₀ i - ∑ i ∈ S₀ᶜ, mriWeight S₀ X₀ 0 i * Y₀ i :=
  ((multiregression_implied_weights S₀ X₀ S₀_nonempty S₀_compl_nonempty
    isUnit_covariateScatter_S₀ isUnit_covariateScatter_S₀_compl).2.1 Y₀ θt θc θt_min θc_min).2.2.2 0

-- The weights sum to one in each group, here at the profile `0` and at every profile.
example : ∑ i ∈ S₀, mriWeight S₀ X₀ 0 i = 1 ∧ ∑ i ∈ S₀ᶜ, mriWeight S₀ X₀ 0 i = 1 := by
  rw [show (0 : Fin 1 → ℝ) = fun _ => 0 from rfl, S₀_compl]
  simp only [mriWeight_X₀]
  simp [S₀, X₀]
  norm_num

example (x : Fin 1 → ℝ) : ∑ i ∈ S₀, mriWeight S₀ X₀ x i = 1 ∧ ∑ i ∈ S₀ᶜ, mriWeight S₀ X₀ x i = 1 :=
  (multiregression_implied_weights S₀ X₀ S₀_nonempty S₀_compl_nonempty
    isUnit_covariateScatter_S₀ isUnit_covariateScatter_S₀_compl).2.2.1 x

/-! Here `n_t • S_t = n_c • S_c` (both are `6`), so the single-regression weights are the
two-regression weights at `X̄`: for unit `0`, both are `1/12`. -/

private theorem card_smul_covariateScatter :
    (#S₀ : ℝ) • covariateScatter S₀ X₀ = (#S₀ᶜ : ℝ) • covariateScatter S₀ᶜ X₀ := by
  rw [covariateScatter_S₀, covariateScatter_S₀_compl, S₀_compl]
  simp [S₀]

private theorem inv_four :
    (of fun _ _ => (4 : ℝ) : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = of fun _ _ => 1 / 4 := by
  refine Matrix.inv_eq_right_inv ?_
  ext a b
  fin_cases a
  fin_cases b
  simp [Matrix.mul_apply]

-- The single-regression weight of unit `0`, from the definition of `uriWeight`.
example : uriWeight S₀ X₀ 0 = 1 / 12 := by
  have hA : covariateScatter S₀ X₀ + covariateScatter S₀ᶜ X₀ = of fun _ _ => 4 := by
    rw [covariateScatter_S₀, covariateScatter_S₀_compl]
    ext a b
    simp
    norm_num
  rw [uriWeight, ite_eq_left (by decide), hA, inv_four, covariateMean_S₀, pooledMean_X₀, S₀_compl]
  simp [X₀, dotProduct, mulVec, S₀]
  norm_num

example : uriWeight S₀ X₀ 0 = mriWeight S₀ X₀ (pooledMean X₀) 0 :=
  (multiregression_implied_weights S₀ X₀ S₀_nonempty S₀_compl_nonempty
    isUnit_covariateScatter_S₀ isUnit_covariateScatter_S₀_compl).2.2.2 card_smul_covariateScatter 0

/-! Without `n_t • S_t = n_c • S_c` the two weights may differ. Five units, one covariate: the
treated units `0, 1` have covariates `0, 1` and the control units `2, 3, 4` have covariates
`0, 1, 2`. Then `X̄_t = 1/2`, `X̄_c = 1`, `X̄ = 4/5`, `S_t = 1/2` and `S_c = 2`, so `n_t • S_t = 1`
and `n_c • S_c = 6`; unit `0` has single-regression weight `2/5` and two-regression weight `1/5`
at `X̄`. -/

private def S₁ : Finset (Fin 5) := {0, 1}

private noncomputable def X₁ : Fin 5 → Fin 1 → ℝ := fun i _ => ![0, 1, 0, 1, 2] i

private theorem S₁_compl : S₁ᶜ = {2, 3, 4} := by decide

private theorem inv_half :
    (of fun _ _ => (1 / 2 : ℝ) : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = of fun _ _ => 2 := by
  refine Matrix.inv_eq_right_inv ?_
  ext a b
  fin_cases a
  fin_cases b
  simp [Matrix.mul_apply]

example : uriWeight S₁ X₁ 0 = 2 / 5 ∧ mriWeight S₁ X₁ (pooledMean X₁) 0 = 1 / 5 := by
  have hmS : covariateMean S₁ X₁ = fun _ => 1 / 2 := by
    ext j
    simp [covariateMean, S₁, X₁]
  have hmC : covariateMean S₁ᶜ X₁ = fun _ => 1 := by
    ext j
    simp [covariateMean, S₁_compl, X₁]
    norm_num
  have hS : covariateScatter S₁ X₁ = of fun _ _ => 1 / 2 := by
    ext a b
    rw [covariateScatter, hmS]
    simp [S₁, X₁, vecMulVec]
    norm_num
  have hC : covariateScatter S₁ᶜ X₁ = of fun _ _ => 2 := by
    ext a b
    rw [covariateScatter, hmC, S₁_compl]
    simp [X₁, vecMulVec]
    norm_num
  have hX : pooledMean X₁ = fun _ => 4 / 5 := by
    ext j
    simp [pooledMean, X₁, Fin.sum_univ_five]
    norm_num
  have hinv : (of fun _ _ => (5 / 2 : ℝ) : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = of fun _ _ => 2 / 5 := by
    refine Matrix.inv_eq_right_inv ?_
    ext a b
    fin_cases a
    fin_cases b
    simp [Matrix.mul_apply]
  have hA : covariateScatter S₁ X₁ + covariateScatter S₁ᶜ X₁ = of fun _ _ => 5 / 2 := by
    rw [hS, hC]
    ext a b
    simp
    norm_num
  refine ⟨?_, ?_⟩
  · rw [uriWeight, ite_eq_left (by decide), hA, hinv, hmS, hX, S₁_compl]
    simp [X₁, dotProduct, mulVec, S₁]
    norm_num
  · rw [mriWeight, ite_eq_left (by decide), hS, inv_half, hmS, hX]
    simp [X₁, dotProduct, mulVec, S₁]
    norm_num
