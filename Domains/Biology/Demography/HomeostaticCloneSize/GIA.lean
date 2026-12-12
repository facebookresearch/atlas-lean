/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Demography.HomeostaticCloneSize.Model
public import MathlibExt.Probability.Distributions.NegativeBinomialMeasureVariance
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The stationary immigration–birth–death clone (GIA0) -/

open MeasureTheory ProbabilityTheory Set Polynomial

@[expose] public section

namespace Domains.Biology.Demography.HomeostaticCloneSize

/-- The stationary mean of committed cells for one conserved renewing cell. The rate
ratios are `p = λ₁/γ`, `q = λ₂/γ`, with time measured in units of the committed loss rate.

Source: Parigini and Greulich, [eLife 9:e56532, Appendix 1, equations (20)–(22)](https://doi.org/10.7554/eLife.56532). -/
noncomputable def giaMean (p q : ℝ) : ℝ := p / (1 - q)

/-- The exact count law in GIA0: a negative binomial law of size `p/q` and mean
`p/(1−q)` if `0 < q < 1`, and a Poisson law of mean `p` if `q = 0`.

Source: Parigini and Greulich, [eLife 9:e56532, Appendix 1, equations (19), (20), and (27)](https://doi.org/10.7554/eLife.56532). -/
noncomputable def giaLaw (p q : ℝ) : Measure ℕ :=
  if q = 0 then poissonMeasure p.toNNReal else negBinomialMeasure (p / q) (giaMean p q)

/-- The birth–death master-equation right hand side for the committed count. With one
renewing cell, the jump up from `n` has rate `p + q n`; the jump down has rate `n`.
There is no inflow from the nonexistent state `−1` in the zero-state equation.

Source: Parigini and Greulich, [eLife 9:e56532, Appendix 1, equations (15)–(16)](https://doi.org/10.7554/eLife.56532). -/
noncomputable def giaForward (p q : ℝ) (weight : ℕ → ℝ) : ℕ → ℝ
  | 0 => -p * weight 0 + weight 1
  | n + 1 => -(p + q * (n + 1) + (n + 1)) * weight (n + 1) +
      (p + q * n) * weight n + (n + 2) * weight (n + 2)

/-- The birth–death master equation is stationary exactly when each adjacent pair has zero
net flux. The empty-state equation fixes the integration constant to zero.

Source: Parigini and Greulich, [eLife 9:e56532, Appendix 1, equations (16)–(18)](https://doi.org/10.7554/eLife.56532). -/
theorem giaForward_zero_iff_balance (p q : ℝ) (w : ℕ → ℝ) :
    (∀ n, giaForward p q w n = 0) ↔
      ∀ n : ℕ, (n + 1 : ℝ) * w (n + 1) = (p + q * n) * w n := by
  constructor
  · intro h n
    induction n with
    | zero =>
      have he := h 0
      simp only [giaForward] at he
      simp only [Nat.cast_zero, zero_add, mul_zero, add_zero, one_mul]
      linear_combination he
    | succ n ih =>
      have he := h (n + 1)
      simp only [giaForward] at he
      simp only [Nat.cast_succ]
      linear_combination he + ih
  · intro h n
    cases n with
    | zero =>
      have h₀ := h 0
      simp only [giaForward, Nat.cast_zero, mul_zero, add_zero, zero_add, one_mul] at h₀ ⊢
      rw [h₀]
      ring
    | succ n =>
      have h₁ := h n
      have h₂ := h (n + 1)
      simp only [giaForward, Nat.cast_succ] at h₂ ⊢
      linear_combination h₂ - h₁

private theorem gia_params {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hq1 : q < 1) :
    0 < p / q ∧ 0 < giaMean p q ∧
      (p / q) / (p / q + giaMean p q) = 1 - q ∧
      giaMean p q / (p / q + giaMean p q) = q := by
  have hsub : 0 < 1 - q := sub_pos.mpr hq1
  have hpos := div_pos hp hq
  have hm : 0 < giaMean p q := div_pos hp hsub
  have hsum : 0 < p / q + giaMean p q := add_pos hpos hm
  refine ⟨hpos, hm, (div_eq_iff hsum.ne').2 ?_, (div_eq_iff hsum.ne').2 ?_⟩ <;>
    unfold giaMean <;> field_simp <;> ring

/-- The exact stationary mass at each integer count for `0 < q < 1`, written in the
paper's Gamma-ratio form.

Source: Parigini and Greulich, [eLife 9:e56532, Appendix 1, equation (20)](https://doi.org/10.7554/eLife.56532). -/
theorem giaLaw_mass {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hq1 : q < 1) (k : ℕ) :
    (giaLaw p q).real {k} = Real.Gamma (p / q + k) /
      (Real.Gamma ((k : ℝ) + 1) * Real.Gamma (p / q)) * (1 - q) ^ (p / q) * q ^ k := by
  obtain ⟨hθ, hm, h₀, h₁⟩ := gia_params hp hq hq1
  rw [giaLaw, ite_eq_right hq.ne', negBinomialMeasure_real_singleton_eq_gamma hθ hm.le, h₀, h₁]

/-- The negative binomial law in the GIA0 model solves the adjacent flux equations.

Source: Parigini and Greulich, [eLife 9:e56532, Appendix 1, equations (18)–(20)](https://doi.org/10.7554/eLife.56532). -/
theorem giaLaw_balance {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hq1 : q < 1) (k : ℕ) :
    (k + 1 : ℝ) * (giaLaw p q).real {k + 1} =
      (p + q * k) * (giaLaw p q).real {k} := by
  obtain ⟨hθ, hm, h₀, h₁⟩ := gia_params hp hq hq1
  rw [giaLaw, ite_eq_right hq.ne', negBinomialMeasure_real_singleton hθ hm.le,
    negBinomialMeasure_real_singleton hθ hm.le]
  simp only [negBinomialReal, h₀, h₁]
  rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hkf : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hq.ne', hk, hkf]

/-- For positive immigration and subcritical nonzero committed proliferation, the candidate
law is normalized, has the paper's stationary mean, and balances each adjacent flux.

Source: Parigini and Greulich, [eLife 9:e56532, Appendix 1, equations (18)–(22)](https://doi.org/10.7554/eLife.56532). -/
theorem giaLaw_isStationary {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hq1 : q < 1) :
    IsProbabilityMeasure (giaLaw p q) ∧ (∫ k, (k : ℝ) ∂giaLaw p q) = giaMean p q ∧
      ∀ k, giaForward p q (fun n => (giaLaw p q).real {n}) k = 0 := by
  obtain ⟨hθ, hm, _, _⟩ := gia_params hp hq hq1
  have hLaw : giaLaw p q = negBinomialMeasure (p / q) (giaMean p q) := by
    rw [giaLaw, ite_eq_right hq.ne']
  exact ⟨hLaw.symm ▸ isProbabilityMeasure_negBinomialMeasure hθ hm.le,
    hLaw.symm ▸ integral_negBinomialMeasure hθ hm.le,
    (giaForward_zero_iff_balance p q _).mpr (giaLaw_balance hp hq hq1)⟩

/-- With no committed proliferation the Poisson law solves the stationary master equation.

Source: Parigini and Greulich, [eLife 9:e56532, Appendix 1, equations (18) and (27)](https://doi.org/10.7554/eLife.56532). -/
theorem giaLaw_poisson_stationary {p : ℝ} (hp : 0 ≤ p) :
    IsProbabilityMeasure (giaLaw p 0) ∧
      ∀ k, giaForward p 0 (fun n => (giaLaw p 0).real {n}) k = 0 := by
  simp only [giaLaw, ite_true]
  refine ⟨inferInstance, (giaForward_zero_iff_balance _ _ _).mpr fun k => ?_⟩
  simp only [poissonMeasure_real_singleton, Real.coe_toNNReal p hp, zero_mul, add_zero,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hkf : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hk, hkf]

/-- For nonzero committed proliferation, the normalized count has variance exactly `1/p`.
This is the variance in the source's large-renewal Gaussian approximation.

Source: Parigini and Greulich, [eLife 9:e56532, Appendix 1, equation (40)](https://doi.org/10.7554/eLife.56532).

The exact finite-parameter identity is derived here from the negative binomial variance. -/
theorem gia_scaled_variance {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hq1 : q < 1) :
    Var[fun k : ℕ => (k : ℝ) / giaMean p q; giaLaw p q] = 1 / p := by
  obtain ⟨hθ, hm, _, _⟩ := gia_params hp hq hq1
  simp_rw [div_eq_mul_inv, mul_comm _ (giaMean p q)⁻¹]
  rw [giaLaw, ite_eq_right hq.ne', variance_const_mul, variance_natCast_negBinomialMeasure hθ hm.le]
  unfold giaMean
  field_simp [hp.ne', hq.ne', (sub_pos.mpr hq1).ne']
  ring

/-- For `p > 0`, `0 < q < 1`, and `x > 0`, equation (11) gives a continuous interpolation
of the rescaled point-mass expression. This definition does not assert that the
interpolation is a normalized probability density at finite parameters or that the
count law is continuous.

Source: Parigini and Greulich, [eLife 9:e56532, equation (11) and Appendix 1, equation (23)](https://doi.org/10.7554/eLife.56532). -/
noncomputable def giaInterpolation (p q x : ℝ) : ℝ :=
  let m := giaMean p q * x
  (1 - q) ^ (p / q) * q ^ m * Real.Gamma (p / q + m) /
    (x * Real.Gamma (p / q) * Real.Gamma m)

/-- At a positive integer count on the rescaled grid, the interpolation agrees with the
exact mass multiplied by the inverse mesh spacing `giaMean p q`.

Source: Parigini and Greulich, [eLife 9:e56532, Appendix 1, equations (20) and (23)](https://doi.org/10.7554/eLife.56532).

The grid comparison is derived here by the Gamma recurrence. -/
theorem giaInterpolation_grid {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hq1 : q < 1)
    (k : ℕ) (hk : 0 < k) :
    giaInterpolation p q ((k : ℝ) / giaMean p q) = giaMean p q * (giaLaw p q).real {k} := by
  obtain ⟨hθ, hm, _, _⟩ := gia_params hp hq hq1
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hm' : giaMean p q * ((k : ℝ) / giaMean p q) = k := by
    field_simp [hm.ne']
  simp only [giaInterpolation, hm']
  rw [giaLaw_mass hp hq hq1, Real.rpow_natCast, Real.Gamma_add_one hk'.ne']
  field_simp [(Real.Gamma_pos_of_pos hθ).ne', (Real.Gamma_pos_of_pos hk').ne', hm.ne', hk'.ne']

/-- Probability of a committed clone count at most `x` times its stationary mean.
The finite-parameter law is discrete, even in regimes where a continuous limit applies.

Source: Parigini and Greulich, [eLife 9:e56532, Appendix 1, equations (22)–(23)](https://doi.org/10.7554/eLife.56532). -/
noncomputable def giaScaledCDF (p q x : ℝ) : ℝ :=
  (giaLaw p q).real {k : ℕ | (k : ℝ) / giaMean p q ≤ x}

/-- Probability after centering at the stationary mean and dividing by its standard
scale. In the source's `x` units this is the variable `√p (x − 1)`.

Source: Parigini and Greulich, [eLife 9:e56532, Appendix 1, equations (29), (40), and Figure 4](https://doi.org/10.7554/eLife.56532).

The centered form is derived here from the source's Gaussian approximation in `x` units. -/
noncomputable def giaCenteredCDF (p q x : ℝ) : ℝ :=
  (giaLaw p q).real {k : ℕ | Real.sqrt p * ((k : ℝ) / giaMean p q - 1) ≤ x}

end Domains.Biology.Demography.HomeostaticCloneSize
