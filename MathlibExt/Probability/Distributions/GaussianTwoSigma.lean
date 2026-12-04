/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The two-sigma rule for the normal distribution

A real normal random variable with mean `m` and variance `v > 0` lies within two standard
deviations of its mean, in the open interval `(m - 2 √v, m + 2 √v)`, with probability strictly
between `19 / 20` and `24 / 25`.

## Main results

* `gaussianReal_Ioo_two_sigma_gt`: for `v ≠ 0`, the lower bound `19 / 20` for the open
  two-sigma interval; `gaussianReal_Ioo_two_sigma_lt`: for every `v`, the upper bound `24 / 25`.
* `gaussianReal_Icc_two_sigma_gt`: for `v ≠ 0`, the lower bound `19 / 20` for the closed
  two-sigma interval.
* `gaussianReal_Ioo_gt_of_two_sqrt_le`: for `v ≠ 0` and `2 √v ≤ t`, the interval
  `(m - t, m + t)` has probability greater than `19 / 20`.

The proof standardizes to the law `N(0, 1)` and brackets `exp (-x ^ 2 / 2)` on `[-2, 2]` between
the partial sums of degrees `9` and `10` of the exponential series of `exp (-u)` at
`u = x ^ 2 / 2`. The bounds `3.14 < π < 3.15` give `2.505 < √(2π) < 2.51`.

## References

* X. Hao, R. Jiang and T. Chen, "Clustering 16S rRNA for OTU prediction: a method of
  unsupervised Bayesian clustering", *Bioinformatics* 27(5) (2011), 611–618, Section 2.4
  ("Prior setting"), <https://doi.org/10.1093/bioinformatics/btq725>, PMCID PMC3042185.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Real Set Finset
open scoped NNReal ENNReal Nat

/-- Partial sum `∑_{k ≤ n} (-u) ^ k / k!` of the exponential series of `exp (-u)`. -/
private noncomputable def expNegPartialSum (n : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), (-u) ^ k / (k ! : ℝ)

private theorem expNegPartialSum_zero_right (n : ℕ) : expNegPartialSum n 0 = 1 := by
  simp [expNegPartialSum, Finset.sum_range_succ']

private theorem hasDerivAt_expNegPartialSum (n : ℕ) (u : ℝ) :
    HasDerivAt (expNegPartialSum (n + 1)) (-expNegPartialSum n u) u := by
  induction n with
  | zero =>
    have h : expNegPartialSum 1 = fun u => 1 - u := by
      funext u
      simp [expNegPartialSum, Finset.sum_range_succ]
      ring
    rw [h]
    simpa [expNegPartialSum] using (hasDerivAt_id u).const_sub (1 : ℝ)
  | succ n ih =>
    have hfun : expNegPartialSum (n + 1 + 1) =
        fun u => expNegPartialSum (n + 1) u + (-u) ^ (n + 2) / ((n + 2)! : ℝ) := by
      funext u
      simp only [expNegPartialSum]
      rw [Finset.sum_range_succ]
    have hterm : HasDerivAt (fun u : ℝ => (-u) ^ (n + 2) / ((n + 2)! : ℝ))
        (-((-u) ^ (n + 1) / ((n + 1)! : ℝ))) u := by
      have h := ((hasDerivAt_neg u).pow (n + 2)).div_const ((n + 2)! : ℝ)
      convert h using 1
      rw [Nat.factorial_succ (n + 1), show n + 2 - 1 = n + 1 by omega]
      push_cast
      field_simp
      ring
    rw [hfun]
    convert ih.add hterm using 1
    simp only [expNegPartialSum, Finset.sum_range_succ]
    ring

private theorem sign_exp_neg_sub (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (-1) ^ (n + 1) * (exp (-u) - expNegPartialSum n u) := by
  induction n generalizing u with
  | zero =>
    have h := exp_le_one_iff.mpr (neg_nonpos.mpr hu)
    simp only [expNegPartialSum, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one]
    linarith
  | succ n ih =>
    set h : ℝ → ℝ := fun u => (-1) ^ (n + 2) * (exp (-u) - expNegPartialSum (n + 1) u) with hh
    have hderiv : ∀ x, HasDerivAt h ((-1) ^ (n + 1) * (exp (-x) - expNegPartialSum n x)) x := by
      intro x
      have h1 : HasDerivAt (fun x => exp (-x)) (-exp (-x)) x := by
        simpa using (hasDerivAt_neg x).exp
      convert (h1.sub (hasDerivAt_expNegPartialSum n x)).const_mul ((-1 : ℝ) ^ (n + 2)) using 1
      ring
    have hmono : MonotoneOn h (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact fun x _ => (hderiv x).continuousAt.continuousWithinAt
      · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        rw [(hderiv x).deriv]
        exact ih (le_of_lt hx)
    have h0 : h 0 = 0 := by simp [hh, expNegPartialSum_zero_right]
    have hle := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu
    rw [h0] at hle
    exact hle

private theorem expNegPartialSum_nine_le {u : ℝ} (hu : 0 ≤ u) :
    expNegPartialSum 9 u ≤ exp (-u) := by
  have h := sign_exp_neg_sub 9 hu
  norm_num at h
  linarith

private theorem exp_neg_le_expNegPartialSum_ten {u : ℝ} (hu : 0 ≤ u) :
    exp (-u) ≤ expNegPartialSum 10 u := by
  have h := sign_exp_neg_sub 10 hu
  norm_num at h
  linarith

private theorem integral_expNegPartialSum (n : ℕ) :
    ∫ x in (-2 : ℝ)..2, expNegPartialSum n (x ^ 2 / 2) =
      ∑ k ∈ range (n + 1), (-1 / 2 : ℝ) ^ k / (k ! : ℝ) *
        ((2 ^ (2 * k + 1) - (-2) ^ (2 * k + 1)) / (2 * k + 1)) := by
  simp only [expNegPartialSum]
  rw [intervalIntegral.integral_finsetSum fun k _ => by
    apply Continuous.intervalIntegrable
    fun_prop]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfun : (fun x : ℝ => (-(x ^ 2 / 2)) ^ k / (k ! : ℝ)) =
      fun x => (-1 / 2 : ℝ) ^ k / (k ! : ℝ) * x ^ (2 * k) := by
    funext x
    rw [show -(x ^ 2 / 2) = (-1 / 2 : ℝ) * x ^ 2 by ring, mul_pow, ← pow_mul]
    ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_pow]
  push_cast
  ring

private theorem integral_exp_neg_sq_div_two_bounds :
    2.3925 < ∫ x in (-2 : ℝ)..2, exp (-x ^ 2 / 2) ∧
      ∫ x in (-2 : ℝ)..2, exp (-x ^ 2 / 2) < 2.3926 := by
  have hint : IntervalIntegrable (fun x : ℝ => exp (-x ^ 2 / 2)) volume (-2) 2 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  constructor
  · calc (2.3925 : ℝ) < ∫ x in (-2 : ℝ)..2, expNegPartialSum 9 (x ^ 2 / 2) := by
          rw [integral_expNegPartialSum]
          norm_num [Finset.sum_range_succ, Nat.factorial]
      _ ≤ ∫ x in (-2 : ℝ)..2, exp (-x ^ 2 / 2) := by
          refine intervalIntegral.integral_mono_on (by norm_num) ?_ hint fun x _ => ?_
          · exact Continuous.intervalIntegrable (by unfold expNegPartialSum; fun_prop) _ _
          · rw [neg_div]
            exact expNegPartialSum_nine_le (by positivity)
  · calc ∫ x in (-2 : ℝ)..2, exp (-x ^ 2 / 2)
          ≤ ∫ x in (-2 : ℝ)..2, expNegPartialSum 10 (x ^ 2 / 2) := by
          refine intervalIntegral.integral_mono_on (by norm_num) hint ?_ fun x _ => ?_
          · exact Continuous.intervalIntegrable (by unfold expNegPartialSum; fun_prop) _ _
          · rw [neg_div]
            exact exp_neg_le_expNegPartialSum_ten (by positivity)
      _ < 2.3926 := by
          rw [integral_expNegPartialSum]
          norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem sqrt_two_pi_bounds : 2.505 < √(2 * π) ∧ √(2 * π) < 2.51 := by
  have h1 := pi_gt_d2
  have h2 := pi_lt_d2
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  · rw [Real.sqrt_lt' (by norm_num)]
    nlinarith

private theorem gaussianReal_zero_one_real_Ioo :
    (gaussianReal 0 1).real (Ioo (-2) 2) =
      (√(2 * π))⁻¹ * ∫ x in (-2 : ℝ)..2, exp (-x ^ 2 / 2) := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun x _ =>
      gaussianPDFReal_nonneg _ _ _),
    intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul]
  simp [gaussianPDFReal]

private theorem gaussianReal_real_Ioo_two_sigma (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal m v).real (Ioo (m - 2 * √(v : ℝ)) (m + 2 * √(v : ℝ))) =
      (gaussianReal 0 1).real (Ioo (-2) 2) := by
  set σ := √(v : ℝ) with hσ
  have hσpos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hmap : gaussianReal m v = ((gaussianReal 0 1).map (σ * ·)).map (· + m) := by
    rw [gaussianReal_map_const_mul, gaussianReal_map_add_const]
    congr 1
    · ring
    · ext
      simp [hσ]
  rw [hmap, Measure.map_map (measurable_add_const m) (measurable_const_mul σ), measureReal_def,
    Measure.map_apply ((measurable_add_const m).comp (measurable_const_mul σ)) measurableSet_Ioo,
    measureReal_def]
  congr 2
  ext z
  simp only [Set.mem_preimage, Function.comp_apply, Set.mem_Ioo]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith

/-- **Lower two-sigma bound for the normal law.** Let `m` be a real number and `v` a nonzero
nonnegative real number. For the normal law `N(m, v)` on `ℝ` with mean `m` and variance `v`, the
open interval `(m - 2 √v, m + 2 √v)` of points within two standard deviations of the mean has
probability greater than `19 / 20`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.4 ("Prior
setting"), doi:10.1093/bioinformatics/btq725. -/
theorem gaussianReal_Ioo_two_sigma_gt (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    19 / 20 < (gaussianReal m v).real (Ioo (m - 2 * √(v : ℝ)) (m + 2 * √(v : ℝ))) := by
  rw [gaussianReal_real_Ioo_two_sigma m hv, gaussianReal_zero_one_real_Ioo]
  obtain ⟨hI, -⟩ := integral_exp_neg_sq_div_two_bounds
  obtain ⟨-, hs⟩ := sqrt_two_pi_bounds
  rw [← div_eq_inv_mul, lt_div_iff₀ (by positivity)]
  nlinarith

/-- **Upper two-sigma bound for the normal law.** Let `m` be a real number and `v` a nonnegative
real number. For the normal law `N(m, v)` on `ℝ` with mean `m` and variance `v`, the open interval
`(m - 2 √v, m + 2 √v)` has probability less than `24 / 25`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.4 ("Prior
setting"), doi:10.1093/bioinformatics/btq725. -/
theorem gaussianReal_Ioo_two_sigma_lt (m : ℝ) (v : ℝ≥0) :
    (gaussianReal m v).real (Ioo (m - 2 * √(v : ℝ)) (m + 2 * √(v : ℝ))) < 24 / 25 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rw [gaussianReal_real_Ioo_two_sigma m hv, gaussianReal_zero_one_real_Ioo]
  obtain ⟨-, hI⟩ := integral_exp_neg_sq_div_two_bounds
  obtain ⟨hs, -⟩ := sqrt_two_pi_bounds
  rw [← div_eq_inv_mul, div_lt_iff₀ (by positivity)]
  nlinarith

/-- **Lower two-sigma bound on the closed interval.** Let `m` be a real number and `v` a nonzero
nonnegative real number. For the normal law `N(m, v)` on `ℝ` with mean `m` and variance `v`, the
closed interval `[m - 2 √v, m + 2 √v]` has probability greater than `19 / 20`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.4 ("Prior
setting"), doi:10.1093/bioinformatics/btq725. -/
theorem gaussianReal_Icc_two_sigma_gt (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    19 / 20 < (gaussianReal m v).real (Icc (m - 2 * √(v : ℝ)) (m + 2 * √(v : ℝ))) :=
  (gaussianReal_Ioo_two_sigma_gt m hv).trans_le (measureReal_mono Ioo_subset_Icc_self)

/-- **A variance cap keeps most of the normal mass near the mean.** Let `m` and `t` be real
numbers and `v` a nonzero nonnegative real number with `2 √v ≤ t`. For the normal law `N(m, v)` on
`ℝ` with mean `m` and variance `v`, the open interval `(m - t, m + t)` has probability greater than
`19 / 20`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.4 ("Prior
setting"), doi:10.1093/bioinformatics/btq725. -/
theorem gaussianReal_Ioo_gt_of_two_sqrt_le (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {t : ℝ}
    (ht : 2 * √(v : ℝ) ≤ t) : 19 / 20 < (gaussianReal m v).real (Ioo (m - t) (m + t)) :=
  (gaussianReal_Ioo_two_sigma_gt m hv).trans_le
    (measureReal_mono (Ioo_subset_Ioo (by linarith) (by linarith)))

end ProbabilityTheory
