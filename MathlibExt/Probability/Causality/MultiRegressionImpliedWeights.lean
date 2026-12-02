/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Causality.RegressionImpliedWeights

/-!
# Implied weights of the multi-regression imputation estimators

Units `i : ι`, a finite type with `n` elements, carry a treatment indicator, an observed outcome
`Y i` and a covariate vector `X i : κ → ℝ`, for a finite type `κ`. As in
`MathlibExt.Probability.Causality.RegressionImpliedWeights`, the indicator is encoded by the set `S`
of treated units (`Z_i = 1` for `i ∈ S` and `Z_i = 0` for `i ∈ Sᶜ`); `n_t = #S` and `n_c = #Sᶜ` are
the group sizes, `X̄_t` and `X̄_c` the group means of the covariates, `X̄` their full-sample mean,
and `S_t = ∑_{i ∈ S} (X i - X̄_t) * (X i - X̄_t)ᵀ` and
`S_c = ∑_{i ∈ Sᶜ} (X i - X̄_c) * (X i - X̄_c)ᵀ` the scaled within-group covariance matrices;
`Ȳ_t = n_t⁻¹ * ∑_{i ∈ S} Y i` is the mean treated outcome.

Multi-regression imputation (MRI) fits the linear model `Y i = β₀ + β₁ᵀ * X i` by ordinary least
squares separately on the treated units and on the control units, and imputes
`m̂₁(x) = β̂_{0t} + β̂_{1t}ᵀ * x` and `m̂₀(x) = β̂_{0c} + β̂_{1c}ᵀ * x` from the two fits.
Chattopadhyay and Zubizarreta (2023, Proposition 2) show that, when both groups are nonempty and
`S_t` and `S_c` are invertible, its estimators of the average treatment effect, of the average
treatment effect on the treated and of the conditional average treatment effect at a covariate
profile are weighted sums of the outcomes, with the two-regression implied weights `w_i(x)`
(`mriWeight`), and that these weights sum to one in each group.

## Encoding

* `mriRSS T X Y θ = ∑_{i ∈ T} (Y i - (β₀ + β₁ᵀ * X i)) ^ 2` is the residual sum of squares of the
  regression of `Y` on `(1, X i)` over the units of `T`, at `θ = (β₀, β₁) ∈ ℝ × ℝ^κ`. The treated
  fit is a minimizer `θ_t` of `mriRSS S X Y` and the control fit a minimizer `θ_c` of
  `mriRSS Sᶜ X Y`.
* A fit `θ = (β̂₀, β̂₁)` imputes `θ.1 + θ.2 ⬝ᵥ x = β̂₀ + β̂₁ᵀ * x` at `x : κ → ℝ`, so
  `m̂₁(x) = θ_t.1 + θ_t.2 ⬝ᵥ x` and `m̂₀(x) = θ_c.1 + θ_c.2 ⬝ᵥ x`. The estimators are written with
  these imputations, and their weighted forms are proved.
* Outside the intended domain (nonempty groups, invertible matrices) Lean's conventions apply:
  `1 / 0 = 0`, and a singular matrix has inverse `0`.

## Main results

* `multiregression_implied_weights`: if both groups are nonempty and `S_t` and `S_c` are
  invertible, then for every outcome vector each group's least squares fit exists and is unique;
  the MRI estimators of the average treatment effect, of the average treatment effect on the
  treated and of the conditional average treatment effect at every profile `x*` are
  `∑_{i ∈ S} w_i(X̄) * Y i - ∑_{i ∈ Sᶜ} w_i(X̄) * Y i`, `Ȳ_t - ∑_{i ∈ Sᶜ} w_i(X̄_t) * Y i` and
  `∑_{i ∈ S} w_i(x*) * Y i - ∑_{i ∈ Sᶜ} w_i(x*) * Y i`; the weights sum to one in each group at
  every profile; and if `n_t • S_t = n_c • S_c`, the single-regression weights are the
  two-regression weights at `X̄`.

Most parts need less. The treated weights sum to one as soon as `S` is nonempty, and the control
weights as soon as `Sᶜ` is (`sum_mriWeight_of_mem`, `sum_mriWeight_of_compl`). For a group `T`
that is nonempty and whose scaled covariance matrix `S_T` is invertible, the least squares fit on
`T` exists and is unique (`existsUnique_forall_mriRSS_le`). The profile
`x* = S_c * (S_t + S_c)⁻¹ * X̄_t + S_t * (S_t + S_c)⁻¹ * X̄_c` of the single-regression weights is
`X̄` when `n_t • S_t = n_c • S_c`, `S` is nonempty and `S_t + S_c` is invertible
(`uriProfile_eq_pooledMean`).

The proof, under the hypotheses of `multiregression_implied_weights`: a least squares fit on a
group solves that group's normal equations, so its residuals there sum to zero and are orthogonal
to the covariates. The weights `w_i(x)` of the group are affine in `X i`, sum to one and reproduce
`x` (`∑ w_i(x) • X i = x`), so the imputation at `x` is `∑ w_i(x) * Y i` over the group.
Averaging an imputation over a group evaluates it at the group's mean covariate vector, which gives
the forms of the two average effects. The last part combines the identity `w_i^URI = w_i(x*)` of
`uniregression_implied_weights` with `x* = X̄`.

## References

* A. Chattopadhyay and J. R. Zubizarreta, *On the implied weights of linear regression for causal
  inference*, Biometrika 110 (2023), 615–629: Section 3, Proposition 2 and the remarks after it.
-/

@[expose] public section

namespace MathlibExt.Probability.Causality.RegressionImpliedWeights

open Matrix Finset

variable {ι κ : Type*}

-- The residual sum of squares `∑_{i ∈ T} (Y i - (β₀ + β₁ᵀ * X i)) ^ 2` of the regression of `Y` on
-- `(1, X i)` over the units of `T`, at `θ = (β₀, β₁)`.
noncomputable def mriRSS [Fintype κ] (T : Finset ι) (X : ι → κ → ℝ) (Y : ι → ℝ)
    (θ : ℝ × (κ → ℝ)) : ℝ :=
  ∑ i ∈ T, (Y i - (θ.1 + θ.2 ⬝ᵥ X i)) ^ 2

section GroupFit

variable [Fintype κ] (X : ι → κ → ℝ) {T : Finset ι}

-- Pythagoras: from a solution `θ₀` of the normal equations of the regression on `T`, the residual
-- sum of squares grows by the squared change of the fitted values.
theorem mriRSS_eq_add_of_normal (Y : ι → ℝ) (θ₀ θ : ℝ × (κ → ℝ))
    (h1 : ∑ i ∈ T, (Y i - (θ₀.1 + θ₀.2 ⬝ᵥ X i)) = 0)
    (h2 : ∑ i ∈ T, (Y i - (θ₀.1 + θ₀.2 ⬝ᵥ X i)) • X i = 0) :
    mriRSS T X Y θ =
      mriRSS T X Y θ₀ + ∑ i ∈ T, (θ.1 + θ.2 ⬝ᵥ X i - (θ₀.1 + θ₀.2 ⬝ᵥ X i)) ^ 2 := by
  have hcross : ∑ i ∈ T, (Y i - (θ₀.1 + θ₀.2 ⬝ᵥ X i)) *
      (θ.1 + θ.2 ⬝ᵥ X i - (θ₀.1 + θ₀.2 ⬝ᵥ X i)) = 0 := by
    have h : ∀ i, (Y i - (θ₀.1 + θ₀.2 ⬝ᵥ X i)) * (θ.1 + θ.2 ⬝ᵥ X i - (θ₀.1 + θ₀.2 ⬝ᵥ X i)) =
        (θ.1 - θ₀.1) * (Y i - (θ₀.1 + θ₀.2 ⬝ᵥ X i)) +
          (θ.2 - θ₀.2) ⬝ᵥ ((Y i - (θ₀.1 + θ₀.2 ⬝ᵥ X i)) • X i) := by
      intro i
      simp only [dotProduct_smul, smul_eq_mul, sub_dotProduct]
      ring
    rw [sum_congr rfl fun i _ => h i, sum_add_distrib, ← mul_sum, ← dotProduct_sum, h1, h2,
      mul_zero, dotProduct_zero, add_zero]
  have hpt : ∀ i, (Y i - (θ.1 + θ.2 ⬝ᵥ X i)) ^ 2 = (Y i - (θ₀.1 + θ₀.2 ⬝ᵥ X i)) ^ 2 +
      (θ.1 + θ.2 ⬝ᵥ X i - (θ₀.1 + θ₀.2 ⬝ᵥ X i)) ^ 2 -
        2 * ((Y i - (θ₀.1 + θ₀.2 ⬝ᵥ X i)) * (θ.1 + θ.2 ⬝ᵥ X i - (θ₀.1 + θ₀.2 ⬝ᵥ X i))) :=
    fun i => by ring
  rw [mriRSS, mriRSS, sum_congr rfl fun i _ => hpt i, sum_sub_distrib, sum_add_distrib,
    ← mul_sum, hcross, mul_zero, sub_zero]

-- A solution of the normal equations of the regression on `T` minimizes its residual sum of
-- squares.
theorem forall_mriRSS_le_of_normal (Y : ι → ℝ) {θ₀ : ℝ × (κ → ℝ)}
    (h1 : ∑ i ∈ T, (Y i - (θ₀.1 + θ₀.2 ⬝ᵥ X i)) = 0)
    (h2 : ∑ i ∈ T, (Y i - (θ₀.1 + θ₀.2 ⬝ᵥ X i)) • X i = 0) (θ : ℝ × (κ → ℝ)) :
    mriRSS T X Y θ₀ ≤ mriRSS T X Y θ := by
  rw [mriRSS_eq_add_of_normal X Y θ₀ θ h1 h2]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => sq_nonneg _)

-- From a solution `θ` of the normal equations on `T`, with `T` nonempty and `S_T` invertible, the
-- fitted value `θ.1 + θ.2 ⬝ x` at any `x` is `∑_{i ∈ T} w i * Y i`, for weights `w` with
-- `w i = 1 / #T + (X i - X̄_T)ᵀ * S_T⁻¹ * (x - X̄_T)` on `T`.
private theorem fit_eq_sum_mul_of_normal [DecidableEq κ] (hT : T.Nonempty)
    (hA : IsUnit (covariateScatter T X)) (Y : ι → ℝ) {θ : ℝ × (κ → ℝ)}
    (h1 : ∑ i ∈ T, (Y i - (θ.1 + θ.2 ⬝ᵥ X i)) = 0)
    (h2 : ∑ i ∈ T, (Y i - (θ.1 + θ.2 ⬝ᵥ X i)) • X i = 0) (x : κ → ℝ) (w : ι → ℝ)
    (hw : ∀ i ∈ T, w i = 1 / (#T : ℝ) +
      (X i - covariateMean T X) ⬝ᵥ (covariateScatter T X)⁻¹ *ᵥ (x - covariateMean T X)) :
    θ.1 + θ.2 ⬝ᵥ x = ∑ i ∈ T, w i * Y i := by
  obtain ⟨g, hg⟩ : ∃ g, (covariateScatter T X)⁻¹ *ᵥ (x - covariateMean T X) = g := ⟨_, rfl⟩
  rw [hg] at hw
  have hsum : ∑ i ∈ T, w i = 1 := sum_eq_one_of_eq_add X hT w g hw
  have hsumX : ∑ i ∈ T, w i • X i = x := by
    rw [sum_smul_eq_of_eq_add X T w g hw, ← hg, mulVec_mulVec,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hA), one_mulVec, add_sub_cancel]
  -- The weighted residuals vanish.
  have hres : ∑ i ∈ T, w i * (Y i - (θ.1 + θ.2 ⬝ᵥ X i)) = 0 := by
    have h : ∀ i ∈ T, w i * (Y i - (θ.1 + θ.2 ⬝ᵥ X i)) =
        (1 / (#T : ℝ) - covariateMean T X ⬝ᵥ g) * (Y i - (θ.1 + θ.2 ⬝ᵥ X i)) +
          ((Y i - (θ.1 + θ.2 ⬝ᵥ X i)) • X i) ⬝ᵥ g := by
      intro i hi
      rw [hw i hi, smul_dotProduct, smul_eq_mul, sub_dotProduct]
      ring
    rw [sum_congr rfl h, sum_add_distrib, ← mul_sum, h1, mul_zero, zero_add, ← sum_dotProduct, h2,
      zero_dotProduct]
  -- The weights reproduce the affine function `θ.1 + θ.2 ⬝ ·`.
  have hfit : ∑ i ∈ T, w i * (θ.1 + θ.2 ⬝ᵥ X i) = θ.1 + θ.2 ⬝ᵥ x := by
    have h : ∀ i, w i * (θ.1 + θ.2 ⬝ᵥ X i) = θ.1 * w i + θ.2 ⬝ᵥ (w i • X i) := by
      intro i
      rw [dotProduct_smul, smul_eq_mul]
      ring
    rw [sum_congr rfl fun i _ => h i, sum_add_distrib, ← mul_sum, ← dotProduct_sum, hsum, hsumX,
      mul_one]
  calc θ.1 + θ.2 ⬝ᵥ x
      = ∑ i ∈ T, w i * (θ.1 + θ.2 ⬝ᵥ X i) + ∑ i ∈ T, w i * (Y i - (θ.1 + θ.2 ⬝ᵥ X i)) := by
        rw [hfit, hres, add_zero]
    _ = ∑ i ∈ T, w i * Y i := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring

variable [DecidableEq κ]

-- The slope `S_T⁻¹ * ∑_{i ∈ T} Y i • (X i - X̄_T)` of the least squares fit on `T`.
private noncomputable def groupSlope (T : Finset ι) (X : ι → κ → ℝ) (Y : ι → ℝ) : κ → ℝ :=
  (covariateScatter T X)⁻¹ *ᵥ ∑ i ∈ T, Y i • (X i - covariateMean T X)

-- The least squares fit on `T`: the slope, and the intercept `Ȳ_T - slopeᵀ * X̄_T`.
private noncomputable def groupFit (T : Finset ι) (X : ι → κ → ℝ) (Y : ι → ℝ) : ℝ × (κ → ℝ) :=
  (outcomeMean T Y - groupSlope T X Y ⬝ᵥ covariateMean T X, groupSlope T X Y)

-- Its residual at a unit.
private theorem res_groupFit (Y : ι → ℝ) (i : ι) :
    Y i - ((groupFit T X Y).1 + (groupFit T X Y).2 ⬝ᵥ X i) =
      Y i - outcomeMean T Y - groupSlope T X Y ⬝ᵥ (X i - covariateMean T X) := by
  simp only [groupFit, dotProduct_sub]
  ring

-- It solves the normal equations on `T`.
private theorem normal_groupFit (hT : T.Nonempty) (hA : IsUnit (covariateScatter T X))
    (Y : ι → ℝ) :
    (∑ i ∈ T, (Y i - ((groupFit T X Y).1 + (groupFit T X Y).2 ⬝ᵥ X i)) = 0) ∧
      ∑ i ∈ T, (Y i - ((groupFit T X Y).1 + (groupFit T X Y).2 ⬝ᵥ X i)) • X i = 0 := by
  simp only [res_groupFit]
  refine ⟨sum_sub_outcomeMean_sub_dotProduct_sub_covariateMean X hT Y _, ?_⟩
  rw [sum_sub_outcomeMean_sub_dotProduct_sub_covariateMean_smul X hT Y, groupSlope, mulVec_mulVec,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hA), one_mulVec, sub_self]

-- A least squares fit on `T` solves the normal equations on `T`, when `T` is nonempty and `S_T` is
-- invertible.
private theorem normal_of_forall_mriRSS_le (hT : T.Nonempty) (hA : IsUnit (covariateScatter T X))
    (Y : ι → ℝ) {θ : ℝ × (κ → ℝ)} (hθ : ∀ θ', mriRSS T X Y θ ≤ mriRSS T X Y θ') :
    (∑ i ∈ T, (Y i - (θ.1 + θ.2 ⬝ᵥ X i)) = 0) ∧
      ∑ i ∈ T, (Y i - (θ.1 + θ.2 ⬝ᵥ X i)) • X i = 0 := by
  obtain ⟨h1, h2⟩ := normal_groupFit X hT hA Y
  have hle := hθ (groupFit T X Y)
  rw [mriRSS_eq_add_of_normal X Y _ θ h1 h2] at hle
  have hnn : ∀ i ∈ T,
      0 ≤ (θ.1 + θ.2 ⬝ᵥ X i - ((groupFit T X Y).1 + (groupFit T X Y).2 ⬝ᵥ X i)) ^ 2 :=
    fun i _ => sq_nonneg _
  have hsum : ∑ i ∈ T,
      (θ.1 + θ.2 ⬝ᵥ X i - ((groupFit T X Y).1 + (groupFit T X Y).2 ⬝ᵥ X i)) ^ 2 = 0 :=
    le_antisymm (by linarith) (sum_nonneg hnn)
  have hfit : ∀ i ∈ T,
      θ.1 + θ.2 ⬝ᵥ X i = (groupFit T X Y).1 + (groupFit T X Y).2 ⬝ᵥ X i := fun i hi =>
    sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 ((sum_eq_zero_iff_of_nonneg hnn).1 hsum i hi))
  exact ⟨(sum_congr rfl fun i hi => by rw [hfit i hi]).trans h1,
    (sum_congr rfl fun i hi => by rw [hfit i hi]).trans h2⟩

-- For a least squares fit `θ` on `T`, with `T` nonempty and `S_T` invertible, the imputation
-- `θ.1 + θ.2 ⬝ x` at any `x` is `∑_{i ∈ T} w i * Y i`, for weights `w` with
-- `w i = 1 / #T + (X i - X̄_T)ᵀ * S_T⁻¹ * (x - X̄_T)` on `T`.
private theorem fit_eq_sum_mul_of_forall_mriRSS_le (hT : T.Nonempty)
    (hA : IsUnit (covariateScatter T X)) (Y : ι → ℝ) {θ : ℝ × (κ → ℝ)}
    (hθ : ∀ θ', mriRSS T X Y θ ≤ mriRSS T X Y θ') (x : κ → ℝ) (w : ι → ℝ)
    (hw : ∀ i ∈ T, w i = 1 / (#T : ℝ) +
      (X i - covariateMean T X) ⬝ᵥ (covariateScatter T X)⁻¹ *ᵥ (x - covariateMean T X)) :
    θ.1 + θ.2 ⬝ᵥ x = ∑ i ∈ T, w i * Y i :=
  fit_eq_sum_mul_of_normal X hT hA Y (normal_of_forall_mriRSS_le X hT hA Y hθ).1
    (normal_of_forall_mriRSS_le X hT hA Y hθ).2 x w hw

-- With `T` nonempty and `S_T` invertible, the least squares fit on `T` exists and is unique.
theorem existsUnique_forall_mriRSS_le (hT : T.Nonempty) (hA : IsUnit (covariateScatter T X))
    (Y : ι → ℝ) : ∃! θ : ℝ × (κ → ℝ), ∀ θ', mriRSS T X Y θ ≤ mriRSS T X Y θ' := by
  obtain ⟨h1, h2⟩ := normal_groupFit X hT hA Y
  refine ⟨groupFit T X Y, forall_mriRSS_le_of_normal X Y h1 h2, fun θ hθ => ?_⟩
  -- Two fits impute the same value at every `x`.
  have key (x : κ → ℝ) : θ.1 + θ.2 ⬝ᵥ x = (groupFit T X Y).1 + (groupFit T X Y).2 ⬝ᵥ x := by
    rw [fit_eq_sum_mul_of_forall_mriRSS_le X hT hA Y hθ x _ fun _ _ => rfl,
      fit_eq_sum_mul_of_normal X hT hA Y h1 h2 x _ fun _ _ => rfl]
  have h0 := key 0
  simp only [dotProduct_zero, add_zero] at h0
  refine Prod.ext h0 (funext fun j => ?_)
  have hj := key (Pi.single j 1)
  rw [dotProduct_single, dotProduct_single, mul_one, mul_one, h0] at hj
  exact add_left_cancel hj

end GroupFit

section Averages

variable [Fintype κ] (X : ι → κ → ℝ)

-- Averaging an imputation over a nonempty group evaluates it at the group's mean covariate vector.
private theorem inv_card_mul_sum_fit {T : Finset ι} (hT : T.Nonempty) (θ : ℝ × (κ → ℝ)) :
    (#T : ℝ)⁻¹ * ∑ i ∈ T, (θ.1 + θ.2 ⬝ᵥ X i) = θ.1 + θ.2 ⬝ᵥ covariateMean T X := by
  have hT0 : (#T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hT.card_pos.ne'
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← dotProduct_sum, covariateMean, dotProduct_smul,
    smul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hT0, one_mul]

omit [Fintype κ] in
-- The full-sample mean is the mean over all units.
theorem pooledMean_eq_covariateMean_univ [Fintype ι] : pooledMean X = covariateMean univ X := by
  rw [pooledMean, covariateMean, card_univ]

end Averages

section Estimators

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (X : ι → κ → ℝ) {S : Finset ι}

-- The treated weights are `1 / n_t + (X i - X̄_t)ᵀ * S_t⁻¹ * (x - X̄_t)`.
theorem mriWeight_of_mem (x : κ → ℝ) {i : ι} (hi : i ∈ S) :
    mriWeight S X x i = 1 / (#S : ℝ) +
      (X i - covariateMean S X) ⬝ᵥ (covariateScatter S X)⁻¹ *ᵥ (x - covariateMean S X) := by
  rw [mriWeight, ite_eq_left hi]

-- The control weights are `1 / n_c + (X i - X̄_c)ᵀ * S_c⁻¹ * (x - X̄_c)`.
theorem mriWeight_of_mem_compl (x : κ → ℝ) {i : ι} (hi : i ∈ Sᶜ) :
    mriWeight S X x i = 1 / (#Sᶜ : ℝ) +
      (X i - covariateMean Sᶜ X) ⬝ᵥ (covariateScatter Sᶜ X)⁻¹ *ᵥ (x - covariateMean Sᶜ X) := by
  rw [mriWeight, ite_eq_right (mem_compl.1 hi)]

-- The treated weights sum to one at every profile.
theorem sum_mriWeight_of_mem (hS : S.Nonempty) (x : κ → ℝ) : ∑ i ∈ S, mriWeight S X x i = 1 :=
  sum_eq_one_of_eq_add X hS _ _ fun _ hi => mriWeight_of_mem X x hi

-- The control weights sum to one at every profile.
theorem sum_mriWeight_of_compl (hSc : Sᶜ.Nonempty) (x : κ → ℝ) :
    ∑ i ∈ Sᶜ, mriWeight S X x i = 1 :=
  sum_eq_one_of_eq_add X hSc _ _ fun _ hi => mriWeight_of_mem_compl X x hi

-- The treated imputation `m̂₁(x)` is `∑_{i ∈ S} w_i(x) * Y i`.
private theorem fit_eq_sum_mriWeight_of_mem (hS : S.Nonempty)
    (ht : IsUnit (covariateScatter S X)) (Y : ι → ℝ) {θ : ℝ × (κ → ℝ)}
    (hθ : ∀ θ', mriRSS S X Y θ ≤ mriRSS S X Y θ') (x : κ → ℝ) :
    θ.1 + θ.2 ⬝ᵥ x = ∑ i ∈ S, mriWeight S X x i * Y i :=
  fit_eq_sum_mul_of_forall_mriRSS_le X hS ht Y hθ x _ fun _ hi => mriWeight_of_mem X x hi

-- The control imputation `m̂₀(x)` is `∑_{i ∈ Sᶜ} w_i(x) * Y i`.
private theorem fit_eq_sum_mriWeight_of_compl (hSc : Sᶜ.Nonempty)
    (hc : IsUnit (covariateScatter Sᶜ X)) (Y : ι → ℝ) {θ : ℝ × (κ → ℝ)}
    (hθ : ∀ θ', mriRSS Sᶜ X Y θ ≤ mriRSS Sᶜ X Y θ') (x : κ → ℝ) :
    θ.1 + θ.2 ⬝ᵥ x = ∑ i ∈ Sᶜ, mriWeight S X x i * Y i :=
  fit_eq_sum_mul_of_forall_mriRSS_le X hSc hc Y hθ x _ fun _ hi => mriWeight_of_mem_compl X x hi

-- The MRI estimator of the average treatment effect.
theorem mri_ate_eq (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) (ht : IsUnit (covariateScatter S X))
    (hc : IsUnit (covariateScatter Sᶜ X)) (Y : ι → ℝ) {θt θc : ℝ × (κ → ℝ)}
    (hθt : ∀ θ', mriRSS S X Y θt ≤ mriRSS S X Y θ')
    (hθc : ∀ θ', mriRSS Sᶜ X Y θc ≤ mriRSS Sᶜ X Y θ') :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i, (θt.1 + θt.2 ⬝ᵥ X i - (θc.1 + θc.2 ⬝ᵥ X i)) =
      ∑ i ∈ S, mriWeight S X (pooledMean X) i * Y i -
        ∑ i ∈ Sᶜ, mriWeight S X (pooledMean X) i * Y i := by
  have hU : (univ : Finset ι).Nonempty := hS.mono (subset_univ S)
  rw [sum_sub_distrib, mul_sub, ← card_univ, inv_card_mul_sum_fit X hU, inv_card_mul_sum_fit X hU,
    ← pooledMean_eq_covariateMean_univ, fit_eq_sum_mriWeight_of_mem X hS ht Y hθt,
    fit_eq_sum_mriWeight_of_compl X hSc hc Y hθc]

-- The MRI estimators of the average treatment effect on the treated: the average of the imputed
-- effects over the treated units, and the average of the observed treated outcomes minus their
-- imputed control outcomes.
theorem mri_att_eq (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) (ht : IsUnit (covariateScatter S X))
    (hc : IsUnit (covariateScatter Sᶜ X)) (Y : ι → ℝ) {θt θc : ℝ × (κ → ℝ)}
    (hθt : ∀ θ', mriRSS S X Y θt ≤ mriRSS S X Y θ')
    (hθc : ∀ θ', mriRSS Sᶜ X Y θc ≤ mriRSS Sᶜ X Y θ') :
    (#S : ℝ)⁻¹ * ∑ i ∈ S, (θt.1 + θt.2 ⬝ᵥ X i - (θc.1 + θc.2 ⬝ᵥ X i)) =
        (#S : ℝ)⁻¹ * ∑ i ∈ S, Y i - ∑ i ∈ Sᶜ, mriWeight S X (covariateMean S X) i * Y i ∧
      (#S : ℝ)⁻¹ * ∑ i ∈ S, (Y i - (θc.1 + θc.2 ⬝ᵥ X i)) =
        (#S : ℝ)⁻¹ * ∑ i ∈ S, Y i - ∑ i ∈ Sᶜ, mriWeight S X (covariateMean S X) i * Y i := by
  -- The treated fit passes through the treated means: `m̂₁(X̄_t) = Ȳ_t`.
  have hY : θt.1 + θt.2 ⬝ᵥ covariateMean S X = (#S : ℝ)⁻¹ * ∑ i ∈ S, Y i := by
    rw [fit_eq_sum_mriWeight_of_mem X hS ht Y hθt, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mriWeight_of_mem X _ hi, sub_self, mulVec_zero, dotProduct_zero, add_zero, one_div]
  have hC := fit_eq_sum_mriWeight_of_compl X hSc hc Y hθc (covariateMean S X)
  refine ⟨?_, ?_⟩
  · rw [sum_sub_distrib, mul_sub, inv_card_mul_sum_fit X hS, inv_card_mul_sum_fit X hS, hY, hC]
  · rw [sum_sub_distrib, mul_sub, inv_card_mul_sum_fit X hS, hC]

-- If `n_t • S_t = n_c • S_c`, `S` is nonempty and `S_t + S_c` is invertible, then the profile
-- `x* = S_c * (S_t + S_c)⁻¹ * X̄_t + S_t * (S_t + S_c)⁻¹ * X̄_c` is the full-sample mean `X̄`.
theorem uriProfile_eq_pooledMean (hS : S.Nonempty)
    (hA : IsUnit (covariateScatter S X + covariateScatter Sᶜ X))
    (h : (#S : ℝ) • covariateScatter S X = (#Sᶜ : ℝ) • covariateScatter Sᶜ X) :
    uriProfile S X = pooledMean X := by
  have hn : (Fintype.card ι : ℝ) = #S + #Sᶜ := by
    exact_mod_cast (card_add_card_compl S).symm
  have hn0 : (Fintype.card ι : ℝ) ≠ 0 := by
    rw [hn]
    have : (0 : ℝ) < #S := Nat.cast_pos.2 hS.card_pos
    positivity
  have hAA : (covariateScatter S X + covariateScatter Sᶜ X) *
      (covariateScatter S X + covariateScatter Sᶜ X)⁻¹ = 1 :=
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hA)
  -- `n • M = c • (S_t + S_c)` gives `n • (M * (S_t + S_c)⁻¹ * v) = c • v`.
  have key (M : Matrix κ κ ℝ) (c : ℝ) (v : κ → ℝ)
      (hM : (Fintype.card ι : ℝ) • M = c • (covariateScatter S X + covariateScatter Sᶜ X)) :
      (Fintype.card ι : ℝ) • ((M * (covariateScatter S X + covariateScatter Sᶜ X)⁻¹) *ᵥ v) =
        c • v := by
    rw [← smul_mulVec, ← Matrix.smul_mul, hM, Matrix.smul_mul, hAA, smul_mulVec, one_mulVec]
  have hc' : (Fintype.card ι : ℝ) • covariateScatter Sᶜ X =
      (#S : ℝ) • (covariateScatter S X + covariateScatter Sᶜ X) := by
    rw [hn, add_smul, smul_add, h, add_comm]
  have ht' : (Fintype.card ι : ℝ) • covariateScatter S X =
      (#Sᶜ : ℝ) • (covariateScatter S X + covariateScatter Sᶜ X) := by
    rw [hn, add_smul, smul_add, h, add_comm]
  rw [← smul_right_inj hn0, uriProfile, smul_add, key _ _ _ hc', key _ _ _ ht', pooledMean_eq X S,
    smul_smul, mul_inv_cancel₀ hn0, one_smul]

-- If `n_t • S_t = n_c • S_c`, the single-regression weights are the two-regression weights at `X̄`.
theorem uriWeight_eq_mriWeight_pooledMean (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (ht : IsUnit (covariateScatter S X)) (hc : IsUnit (covariateScatter Sᶜ X))
    (h : (#S : ℝ) • covariateScatter S X = (#Sᶜ : ℝ) • covariateScatter Sᶜ X) (i : ι) :
    uriWeight S X i = mriWeight S X (pooledMean X) i := by
  rw [← uriProfile_eq_pooledMean X hS (isUnit_covariateScatter_add X Sᶜ ht) h]
  -- Clause 5 of `uniregression_implied_weights` on purpose: the graph records the prerequisite.
  exact (uniregression_implied_weights S X hS hSc ht hc).2.2.2.2.2.1 i

end Estimators

section Main

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Implied weights of the multi-regression imputation estimators.** Let the units form a finite
type `ι` with `n` elements, let `S` be the set of treated units (treatment indicator `Z_i = 1` for
`i ∈ S` and `Z_i = 0` for `i ∈ Sᶜ`), with `S` and `Sᶜ` nonempty, and let the covariate vectors
`X i ∈ ℝ^κ` have invertible scaled within-group covariance matrices
`S_t = ∑_{i ∈ S} (X i - X̄_t) * (X i - X̄_t)ᵀ` and `S_c = ∑_{i ∈ Sᶜ} (X i - X̄_c) * (X i - X̄_c)ᵀ`,
where `X̄_t` and `X̄_c` are the group means of the covariates. Write `n_t = #S`, `n_c = #Sᶜ` and
`X̄ = n⁻¹ * ∑ᵢ X i`. For an outcome vector `Y : ι → ℝ`, write `Ȳ_t = n_t⁻¹ * ∑_{i ∈ S} Y i`;
multi-regression imputation (MRI) fits the model `Y i = β₀ + β₁ᵀ * X i` by ordinary least squares
on the treated units and, separately, on the control units: the treated fit
`(β̂_{0t}, β̂_{1t})` minimizes `∑_{i ∈ S} (Y i - (β₀ + β₁ᵀ * X i)) ^ 2` and the control fit
`(β̂_{0c}, β̂_{1c})` minimizes `∑_{i ∈ Sᶜ} (Y i - (β₀ + β₁ᵀ * X i)) ^ 2` over
`(β₀, β₁) ∈ ℝ × ℝ^κ` (`mriRSS`). MRI imputes `m̂₁(x) = β̂_{0t} + β̂_{1t}ᵀ * x` and
`m̂₀(x) = β̂_{0c} + β̂_{1c}ᵀ * x`. Let `w_i(x)` be the two-regression implied weights (`mriWeight`)
and `w_i^URI` the single-regression implied weights (`uriWeight`). Then:
1. for every outcome vector `Y`, the treated fit and the control fit exist and are unique;
2. for every `Y`, the MRI estimator of the average treatment effect is
   `n⁻¹ * ∑ᵢ (m̂₁(X i) - m̂₀(X i)) = ∑_{i ∈ S} w_i(X̄) * Y i - ∑_{i ∈ Sᶜ} w_i(X̄) * Y i`;
3. for every `Y`, the MRI estimator of the average treatment effect on the treated, the average
   `n_t⁻¹ * ∑_{i ∈ S} (m̂₁(X i) - m̂₀(X i))` of the imputed effects over the treated units, is
   `Ȳ_t - ∑_{i ∈ Sᶜ} w_i(X̄_t) * Y i`, and so is `n_t⁻¹ * ∑_{i ∈ S} (Y i - m̂₀(X i))`, which keeps
   the observed treated outcomes;
4. for every `Y` and every covariate profile `x* ∈ ℝ^κ`, the MRI estimator of the conditional
   average treatment effect at `x*` is
   `m̂₁(x*) - m̂₀(x*) = ∑_{i ∈ S} w_i(x*) * Y i - ∑_{i ∈ Sᶜ} w_i(x*) * Y i`;
5. `∑_{i ∈ S} w_i(x) = 1` and `∑_{i ∈ Sᶜ} w_i(x) = 1` for every `x ∈ ℝ^κ`;
6. if `n_t • S_t = n_c • S_c`, then `w_i^URI = w_i(X̄)` for every unit `i`.

The weights are a function of `S`, `X` and the profile alone, so the same weights serve every
outcome vector.

Source: A. Chattopadhyay and J. R. Zubizarreta, *On the implied weights of linear regression for
causal inference*, Biometrika 110 (2023), 615–629: Section 3, Proposition 2 (clauses 2 to 5) and the
remarks after it (the weights do not depend on the outcomes, and clause 6). -/
theorem multiregression_implied_weights (S : Finset ι) (X : ι → κ → ℝ) (hS : S.Nonempty)
    (hSc : Sᶜ.Nonempty) (ht : IsUnit (covariateScatter S X))
    (hc : IsUnit (covariateScatter Sᶜ X)) :
    (∀ Y : ι → ℝ, (∃! θ : ℝ × (κ → ℝ), ∀ θ', mriRSS S X Y θ ≤ mriRSS S X Y θ') ∧
      ∃! θ : ℝ × (κ → ℝ), ∀ θ', mriRSS Sᶜ X Y θ ≤ mriRSS Sᶜ X Y θ') ∧
    (∀ (Y : ι → ℝ) (θt θc : ℝ × (κ → ℝ)), (∀ θ', mriRSS S X Y θt ≤ mriRSS S X Y θ') →
      (∀ θ', mriRSS Sᶜ X Y θc ≤ mriRSS Sᶜ X Y θ') →
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, (θt.1 + θt.2 ⬝ᵥ X i - (θc.1 + θc.2 ⬝ᵥ X i)) =
          ∑ i ∈ S, mriWeight S X (pooledMean X) i * Y i -
            ∑ i ∈ Sᶜ, mriWeight S X (pooledMean X) i * Y i ∧
        (#S : ℝ)⁻¹ * ∑ i ∈ S, (θt.1 + θt.2 ⬝ᵥ X i - (θc.1 + θc.2 ⬝ᵥ X i)) =
          (#S : ℝ)⁻¹ * ∑ i ∈ S, Y i - ∑ i ∈ Sᶜ, mriWeight S X (covariateMean S X) i * Y i ∧
        (#S : ℝ)⁻¹ * ∑ i ∈ S, (Y i - (θc.1 + θc.2 ⬝ᵥ X i)) =
          (#S : ℝ)⁻¹ * ∑ i ∈ S, Y i - ∑ i ∈ Sᶜ, mriWeight S X (covariateMean S X) i * Y i ∧
        ∀ x : κ → ℝ, θt.1 + θt.2 ⬝ᵥ x - (θc.1 + θc.2 ⬝ᵥ x) =
          ∑ i ∈ S, mriWeight S X x i * Y i - ∑ i ∈ Sᶜ, mriWeight S X x i * Y i) ∧
    (∀ x : κ → ℝ, ∑ i ∈ S, mriWeight S X x i = 1 ∧ ∑ i ∈ Sᶜ, mriWeight S X x i = 1) ∧
    ((#S : ℝ) • covariateScatter S X = (#Sᶜ : ℝ) • covariateScatter Sᶜ X →
      ∀ i, uriWeight S X i = mriWeight S X (pooledMean X) i) := by
  refine ⟨fun Y => ⟨existsUnique_forall_mriRSS_le X hS ht Y,
      existsUnique_forall_mriRSS_le X hSc hc Y⟩,
    fun Y θt θc hθt hθc => ⟨mri_ate_eq X hS hSc ht hc Y hθt hθc,
      (mri_att_eq X hS hSc ht hc Y hθt hθc).1, (mri_att_eq X hS hSc ht hc Y hθt hθc).2,
      fun x => by
        rw [fit_eq_sum_mriWeight_of_mem X hS ht Y hθt,
          fit_eq_sum_mriWeight_of_compl X hSc hc Y hθc]⟩,
    fun x => ⟨sum_mriWeight_of_mem X hS x, sum_mriWeight_of_compl X hSc x⟩,
    fun h => uriWeight_eq_mriWeight_pooledMean X hS hSc ht hc h⟩

end Main

end MathlibExt.Probability.Causality.RegressionImpliedWeights
