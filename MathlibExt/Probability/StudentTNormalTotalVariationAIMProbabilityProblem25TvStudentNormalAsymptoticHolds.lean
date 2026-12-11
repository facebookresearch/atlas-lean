/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.Probability.Distributions.StudentT

/-!
# The asymptotic total variation distance between Student and normal laws

The definitions
`MathlibExt.Probability.StudentTNormalTotalVariationAIMProbabilityProblem25Wanted.studentTDensity`,
`MathlibExt.Probability.StudentTNormalTotalVariationAIMProbabilityProblem25Wanted.tvStudentNormal`,
`MathlibExt.Probability.StudentTNormalTotalVariationAIMProbabilityProblem25Wanted.pinelisConstant`,
and
[`MathlibExt.Probability.StudentTNormalTotalVariationAIMProbabilityProblem25Wanted.tvStudentNormalAsymptotic`](https://aimpl.org/steinhd/1/)
state the real-parameter asymptotic using the integral of the absolute density difference.

## Main results

* [`MathlibExt.Probability.StudentTNormalTotalVariationAIMProbabilityProblem25Wanted.tvStudentNormalAsymptotic_holds`](https://doi.org/10.1051/ps/2014014):
  the scaled total variation distance tends to Pinelis's constant.

The proof uses Gamma log-convexity and its recurrence for the normalizing correction,
then dominated convergence for the negative part of the density difference.
The limiting integral is evaluated using a polynomial times the Gaussian density as a primitive.

## References

* AimPL: Stein's method and applications in high-dimensional statistics, Section 1, Problem 1.25,
  https://aimpl.org/steinhd/1/.
* I. Pinelis, Exact bounds on the closeness between the Student and standard normal distributions,
  ESAIM: Probab. Stat. 19 (2015), 24-27 (full version arXiv:1101.3328),
  https://doi.org/10.1051/ps/2014014.
-/

@[expose] public section

namespace MathlibExt.Probability.StudentTNormalTotalVariationAIMProbabilityProblem25Wanted

open scoped ENNReal

open MeasureTheory Filter Topology Set

/-- The density of Student's `t` distribution with `r > 0` degrees of freedom,
`Γ((r + 1)/2) / (√(r π) Γ(r/2)) · (1 + x²/r)^{-(r+1)/2}`. -/
noncomputable def studentTDensity (r x : ℝ) : ℝ :=
  Real.Gamma ((r + 1) / 2) / (Real.sqrt (r * Real.pi) * Real.Gamma (r / 2)) *
    (1 + x ^ 2 / r) ^ (-(r + 1) / 2)

/-- `(1/2) ∫ |studentTDensity r - φ|` with `φ = ProbabilityTheory.gaussianPDFReal 0 1`, for every
real `r`. For `r > 0` it is the total variation distance `d_TV(t_r, Z) = (1/2) ∫ |f_r - φ|` between
Student's `t_r` and the standard normal law `Z ∼ N(0, 1)`; for `r ≤ 0`, `studentTDensity r` is `0`
(`√(r π) = 0`), so the value is `1/2` and is not a distance between those laws. -/
noncomputable def tvStudentNormal (r : ℝ) : ℝ :=
  (1 / 2) * ∫ x, |studentTDensity r x - ProbabilityTheory.gaussianPDFReal 0 1 x|

/-- Pinelis's sharp constant for the total variation distance,
`κ = (1/2) √((7 + 5√2)/(π e^{1+√2})) = 0.3164…` (twice the constant `C` of his Theorem 1.2,
which bounds `d_Ko = (1/2) d_TV`). -/
noncomputable def pinelisConstant : ℝ :=
  Real.sqrt ((7 + 5 * Real.sqrt 2) / (Real.pi * Real.exp (1 + Real.sqrt 2))) / 2

/-- AimPL Problem 1.25 (b) and (c): `r · d_TV(t_r, Z) → κ` as `r → ∞`, so `κ` is the best
constant in (a) and `d_TV(t_r, Z)` is eventually at least `c' / r` for every `c' < κ`. -/
def tvStudentNormalAsymptotic : Prop :=
  Tendsto (fun r : ℝ => r * tvStudentNormal r) atTop (𝓝 pinelisConstant)

private noncomputable def c (r : ℝ) : ℝ :=
  Real.Gamma ((r + 1) / 2) / (Real.sqrt (r * Real.pi) * Real.Gamma (r / 2))

private lemma c_pos (r : ℝ) (hr : 0 < r) : 0 < c r := by
  unfold c
  exact div_pos (Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (Real.sqrt_pos.2 (mul_pos hr Real.pi_pos))
      (Real.Gamma_pos_of_pos (by linarith)))

private lemma midpoint_gamma (s : ℝ) (hs : 0 < s) :
    Real.Gamma (s + 1 / 2) ^ 2 ≤ s * Real.Gamma s ^ 2 := by
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
    hs (by linarith : 0 < s + 1) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [show (1 / 2 : ℝ) * s + 1 / 2 * (s + 1) = s + 1 / 2 by ring,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  have hG : 0 < Real.Gamma (s + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hsq := (sq_le_sq₀ hG.le (by positivity)).2 h
  rw [mul_pow, Real.sq_sqrt (Real.Gamma_pos_of_pos hs).le,
    Real.sq_sqrt (Real.Gamma_pos_of_pos (by linarith : 0 < s + 1)).le,
    Real.Gamma_add_one hs.ne'] at hsq
  nlinarith [hsq]

private lemma midpoint_gamma_lower (s : ℝ) (hs : 0 < s) :
    s ^ 2 * Real.Gamma s ^ 2 ≤ (s + 1 / 2) * Real.Gamma (s + 1 / 2) ^ 2 := by
  have h := midpoint_gamma (s + 1 / 2) (by linarith)
  rw [show s + 1 / 2 + 1 / 2 = s + 1 by ring, Real.Gamma_add_one hs.ne', mul_pow] at h
  exact h

private lemma c_sq_bounds (r : ℝ) (hr : 0 < r) :
    r / (2 * Real.pi * (r + 1)) ≤ c r ^ 2 ∧ c r ^ 2 ≤ 1 / (2 * Real.pi) := by
  have hG := Real.Gamma_pos_of_pos (div_pos hr (by norm_num : (0 : ℝ) < 2))
  have hGsq : 0 < Real.Gamma (r / 2) ^ 2 := sq_pos_of_pos hG
  have hu := midpoint_gamma (r / 2) (by positivity)
  have hl := midpoint_gamma_lower (r / 2) (by positivity)
  rw [show r / 2 + 1 / 2 = (r + 1) / 2 by ring] at hu hl
  have he : c r ^ 2 = Real.Gamma ((r + 1) / 2) ^ 2 /
      (r * Real.pi * Real.Gamma (r / 2) ^ 2) := by
    rw [c, div_pow, mul_pow, Real.sq_sqrt (mul_pos hr Real.pi_pos).le]
  rw [he]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 4 * Real.pi)]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 2 * Real.pi)]

private lemma c_tendsto : Tendsto c atTop (𝓝 (Real.sqrt (2 * Real.pi))⁻¹) := by
  have hi : Tendsto (fun r : ℝ => (r + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)
  have hl : Tendsto (fun r : ℝ => r / (2 * Real.pi * (r + 1))) atTop
      (𝓝 (1 / (2 * Real.pi))) := by
    have ht := ((tendsto_const_nhds :
      Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).sub hi).div_const (2 * Real.pi)
    simp only [sub_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    field_simp
    ring
  have hsq : Tendsto (fun r : ℝ => c r ^ 2) atTop (𝓝 (1 / (2 * Real.pi))) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      exact (c_sq_bounds r hr).1
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      exact (c_sq_bounds r hr).2
  have ht := hsq.sqrt
  rw [Real.sqrt_div (by norm_num), Real.sqrt_one, one_div] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact Real.sqrt_sq (c_pos r hr).le

private lemma c_step (r : ℝ) (hr : 0 < r) :
    c (r + 2) = c r * (r + 1) / Real.sqrt (r * (r + 2)) := by
  have hG := Real.Gamma_pos_of_pos (div_pos hr (by norm_num : (0 : ℝ) < 2))
  have hr2 : 0 < r + 2 := by linarith
  have hs := Real.sqrt_pos.2 hr
  have hs2 := Real.sqrt_pos.2 hr2
  have hp := Real.sqrt_pos.2 Real.pi_pos
  unfold c
  rw [show (r + 2 + 1) / 2 = (r + 1) / 2 + 1 by ring,
    show (r + 2) / 2 = r / 2 + 1 by ring,
    Real.Gamma_add_one (by linarith : (r + 1) / 2 ≠ 0),
    Real.Gamma_add_one (by linarith : r / 2 ≠ 0),
    Real.sqrt_mul hr.le, Real.sqrt_mul hr.le, Real.sqrt_mul hr2.le]
  field_simp [hG.ne', hs.ne', hs2.ne', hp.ne', hr.ne']
  rw [Real.sq_sqrt hr.le]

private lemma c_step_nonneg (r : ℝ) (hr : 0 < r) : c r ≤ c (r + 2) := by
  rw [c_step r hr]
  have hs : 0 < Real.sqrt (r * (r + 2)) := Real.sqrt_pos.2 (by positivity)
  rw [le_div_iff₀ hs]
  have hle : Real.sqrt (r * (r + 2)) ≤ r + 1 := by
    rw [Real.sqrt_le_iff]
    constructor
    · linarith
    · nlinarith
  exact mul_le_mul_of_nonneg_left hle (c_pos r hr).le

private lemma c_le_limit (r : ℝ) (hr : 0 < r) : c r ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  have hc := (c_sq_bounds r hr).2
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have he : ((Real.sqrt (2 * Real.pi))⁻¹) ^ 2 = 1 / (2 * Real.pi) := by
    rw [inv_pow, Real.sq_sqrt (by positivity), one_div]
  rw [← he] at hc
  exact (sq_le_sq₀ (c_pos r hr).le (inv_pos.2 hs).le).1 hc

private lemma c_delta (s : ℝ) (hs : 0 < s) :
    c (s + 2) - c s = c s /
      (s * (s + 2) + (s + 1) * Real.sqrt (s * (s + 2))) := by
  have hD : 0 < s * (s + 2) := by positivity
  have hS : 0 < Real.sqrt (s * (s + 2)) := Real.sqrt_pos.2 hD
  have hd : 0 < s * (s + 2) + (s + 1) * Real.sqrt (s * (s + 2)) := by positivity
  rw [c_step s hs]
  field_simp [hS.ne', hd.ne']
  have hsq := Real.sq_sqrt hD.le
  have hmul := congrArg (fun y : ℝ => c s * y) hsq
  nlinarith [hmul]

private lemma delta_den_bounds (s : ℝ) (hs : 0 < s) :
    2 * s * (s + 2) ≤ s * (s + 2) + (s + 1) * Real.sqrt (s * (s + 2)) ∧
    s * (s + 2) + (s + 1) * Real.sqrt (s * (s + 2)) ≤ 2 * s * (s + 2) + 1 := by
  have hD : 0 ≤ s * (s + 2) := by positivity
  have hS : Real.sqrt (s * (s + 2)) ≤ s + 1 := by
    rw [Real.sqrt_le_iff]
    constructor
    · linarith
    · nlinarith
  have hsq := Real.sq_sqrt hD
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hS (Real.sqrt_nonneg (s * (s + 2)))]
  · nlinarith [mul_le_mul_of_nonneg_left hS (by linarith : 0 ≤ s + 1)]

private lemma c_delta_upper (s : ℝ) (hs : 0 < s) :
    c (s + 2) - c s ≤ (Real.sqrt (2 * Real.pi))⁻¹ / (2 * s * (s + 2)) := by
  rw [c_delta s hs, div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_right (c_le_limit s hs) (by positivity)).trans
    (mul_le_mul_of_nonneg_left (delta_den_bounds s hs).1 (by positivity))

private lemma c_delta_lower (r s : ℝ) (hr : 0 < r) (hrs : r ≤ s) (hcs : c r ≤ c s) :
    c r / ((2 + 1 / r) * s * (s + 2)) ≤ c (s + 2) - c s := by
  have hs : 0 < s := hr.trans_le hrs
  have hD : r ≤ s * (s + 2) := by nlinarith [sq_nonneg s]
  have hD' : 1 ≤ s * (s + 2) / r := (le_div_iff₀ hr).2 (by simpa only [one_mul] using hD)
  have hd : s * (s + 2) + (s + 1) * Real.sqrt (s * (s + 2)) ≤
      (2 + 1 / r) * s * (s + 2) := by
    have he : (2 + 1 / r) * s * (s + 2) = 2 * s * (s + 2) + s * (s + 2) / r := by ring
    rw [he]
    linarith [(delta_den_bounds s hs).2]
  rw [c_delta s hs, div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left hd (c_pos r hr).le).trans
    (mul_le_mul_of_nonneg_right hcs (by positivity))

private lemma c_shift_mono (r : ℝ) (hr : 0 < r) (n : ℕ) : c r ≤ c (r + 2 * (n : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : 0 < r + 2 * (n : ℝ) := by positivity
    have hstep := c_step_nonneg (r + 2 * (n : ℝ)) hs
    rw [show r + 2 * (n : ℝ) + 2 = r + 2 * ((n + 1 : ℕ) : ℝ) by push_cast; ring] at hstep
    exact ih.trans hstep

private lemma shift_tendsto (r : ℝ) : Tendsto (fun n : ℕ => r + 2 * (n : ℝ)) atTop atTop := by
  exact tendsto_atTop_add_const_left atTop r
    (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)

private lemma c_first_order_upper (r : ℝ) (hr : 0 < r) :
    r * ((Real.sqrt (2 * Real.pi))⁻¹ - c r) ≤ (Real.sqrt (2 * Real.pi))⁻¹ / 4 := by
  have hmono (n : ℕ) :
      c (r + 2 * (n : ℝ)) + (Real.sqrt (2 * Real.pi))⁻¹ / (4 * (r + 2 * (n : ℝ))) ≤
      c r + (Real.sqrt (2 * Real.pi))⁻¹ / (4 * r) := by
    induction n with
    | zero => simp
    | succ n ih =>
      set s := r + 2 * (n : ℝ) with hs_def
      have hs : 0 < s := by dsimp [s]; positivity
      have hdelta := c_delta_upper s hs
      have he : (Real.sqrt (2 * Real.pi))⁻¹ / (4 * s) -
          (Real.sqrt (2 * Real.pi))⁻¹ / (4 * (s + 2)) =
          (Real.sqrt (2 * Real.pi))⁻¹ / (2 * s * (s + 2)) := by field_simp; ring
      have hstep : c (s + 2) + (Real.sqrt (2 * Real.pi))⁻¹ / (4 * (s + 2)) ≤
          c s + (Real.sqrt (2 * Real.pi))⁻¹ / (4 * s) := by linarith
      rw [show r + 2 * ((n + 1 : ℕ) : ℝ) = s + 2 by dsimp [s]; push_cast; ring]
      exact hstep.trans ih
  have hinv : Tendsto (fun n : ℕ => (r + 2 * (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (shift_tendsto r)
  have ht := (c_tendsto.comp (shift_tendsto r)).add
    (hinv.const_mul ((Real.sqrt (2 * Real.pi))⁻¹ / 4))
  have hle : (Real.sqrt (2 * Real.pi))⁻¹ +
      (Real.sqrt (2 * Real.pi))⁻¹ / 4 * 0 ≤ c r + (Real.sqrt (2 * Real.pi))⁻¹ / (4 * r) :=
    le_of_tendsto ht (Eventually.of_forall fun n => by
      simpa [Function.comp_def, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hmono n)
  simp only [mul_zero, add_zero] at hle
  have hle' : (Real.sqrt (2 * Real.pi))⁻¹ - c r ≤
      (Real.sqrt (2 * Real.pi))⁻¹ / (4 * r) := by linarith
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * r)] at hle'
  nlinarith

private lemma c_first_order_lower (r : ℝ) (hr : 0 < r) :
    c r / (4 + 2 / r) ≤ r * ((Real.sqrt (2 * Real.pi))⁻¹ - c r) := by
  set A := c r / (4 + 2 / r) with hA_def
  have hmono (n : ℕ) : c r + A / r ≤ c (r + 2 * (n : ℝ)) + A / (r + 2 * (n : ℝ)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      set s := r + 2 * (n : ℝ) with hs_def
      have hs : 0 < s := by dsimp [s]; positivity
      have hrs : r ≤ s := by
        dsimp [s]
        exact le_add_of_nonneg_right (by positivity)
      have hcs : c r ≤ c s := c_shift_mono r hr n
      have hdelta := c_delta_lower r s hr hrs hcs
      have he : A / s - A / (s + 2) = c r / ((2 + 1 / r) * s * (s + 2)) := by
        dsimp [A]
        field_simp
        ring
      have hstep : c s + A / s ≤ c (s + 2) + A / (s + 2) := by linarith
      rw [show r + 2 * ((n + 1 : ℕ) : ℝ) = s + 2 by dsimp [s]; push_cast; ring]
      exact ih.trans hstep
  have hinv : Tendsto (fun n : ℕ => (r + 2 * (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (shift_tendsto r)
  have ht := (c_tendsto.comp (shift_tendsto r)).add (hinv.const_mul A)
  have hle : c r + A / r ≤ (Real.sqrt (2 * Real.pi))⁻¹ + A * 0 :=
    ge_of_tendsto ht (Eventually.of_forall fun n => by
      simpa only [Function.comp_def, div_eq_mul_inv] using hmono n)
  simp only [mul_zero, add_zero] at hle
  have hle' := (le_sub_iff_add_le').2 hle
  rw [div_le_iff₀ hr] at hle'
  simpa only [mul_comm] using hle'

private lemma c_first_order :
    Tendsto (fun r : ℝ => r * (c r - (Real.sqrt (2 * Real.pi))⁻¹)) atTop
      (𝓝 (-((Real.sqrt (2 * Real.pi))⁻¹ / 4))) := by
  have hi : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hden : Tendsto (fun r : ℝ => 4 + 2 / r) atTop (𝓝 4) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (4 : ℝ)) atTop (𝓝 4)).add (hi.const_mul 2)
  have hlo := c_tendsto.div hden (by norm_num : (4 : ℝ) ≠ 0)
  have ht : Tendsto (fun r : ℝ => r * ((Real.sqrt (2 * Real.pi))⁻¹ - c r)) atTop
      (𝓝 ((Real.sqrt (2 * Real.pi))⁻¹ / 4)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      exact c_first_order_lower r hr
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      exact c_first_order_upper r hr
  convert ht.neg using 1
  ext r
  ring

private lemma log_remainder (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun r : ℝ => r ^ 2 * (Real.log (1 + a / r) - a / r + (a / r) ^ 2 / 2))
      atTop (𝓝 0) := by
  have hi : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have had : Tendsto (fun r : ℝ => a / r) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hi.const_mul a
  have hab : Tendsto (fun r : ℝ => a ^ 3 / r / (1 - a / r)) atTop (𝓝 0) := by
    convert
      (hi.const_mul (a ^ 3)).div
        ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).sub had)
        (by norm_num) using 1 <;>
      simp [div_eq_mul_inv, Pi.mul_def, Pi.inv_def]
  apply squeeze_zero_norm' _ hab
  filter_upwards [eventually_gt_atTop (max a 0)] with r hr
  have hr0 : 0 < r := lt_of_le_of_lt (le_max_right a 0) hr
  have hra : a < r := lt_of_le_of_lt (le_max_left a 0) hr
  have har : 0 ≤ a / r := div_nonneg ha hr0.le
  have har1 : a / r < 1 := (div_lt_one hr0).2 hra
  have h := Real.abs_log_sub_add_sum_range_le
    (by simpa only [abs_neg, abs_of_nonneg har] using har1 : |-(a / r)| < 1) 2
  norm_num [Finset.sum_range_succ] at h
  have heq : -(a / r) + (a / r) ^ 2 / 2 + Real.log (1 + a / r) =
      Real.log (1 + a / r) - a / r + (a / r) ^ 2 / 2 := by ring_nf
  rw [heq, abs_of_nonneg har] at h
  calc
    ‖r ^ 2 * (Real.log (1 + a / r) - a / r + (a / r) ^ 2 / 2)‖ =
        r ^ 2 * |Real.log (1 + a / r) - a / r + (a / r) ^ 2 / 2| := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg r)]
    _ ≤ r ^ 2 * ((a / r) ^ 3 / (1 - a / r)) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg r)
    _ = a ^ 3 / r / (1 - a / r) := by
      field_simp [hr0.ne']

private lemma kernel_log_first_order (x : ℝ) :
    Tendsto (fun r : ℝ => r * (-(r + 1) / 2 * Real.log (1 + x ^ 2 / r) + x ^ 2 / 2))
      atTop (𝓝 (x ^ 4 / 4 - x ^ 2 / 2)) := by
  have hrem := log_remainder (x ^ 2) (sq_nonneg x)
  have hlog := Real.tendsto_mul_log_one_add_div_atTop (x ^ 2)
  have ht := ((hrem.const_mul (-(1 / 2 : ℝ))).add_const (x ^ 4 / 4)).sub
    (hlog.const_mul (1 / 2 : ℝ))
  simp only [mul_zero, zero_add] at ht
  rw [show (1 / 2 : ℝ) * x ^ 2 = x ^ 2 / 2 by ring] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  field_simp [hr.ne']
  ring

private lemma unscale_limit (g : ℝ → ℝ) (b : ℝ)
    (hg : Tendsto (fun r => r * g r) atTop (𝓝 b)) : Tendsto g atTop (𝓝 0) := by
  have hi : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have ht := hg.mul hi
  simp only [mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  field_simp [hr.ne']

private lemma exp_first_order (g : ℝ → ℝ) (b : ℝ)
    (hg : Tendsto (fun r => r * g r) atTop (𝓝 b)) :
    Tendsto (fun r => r * (Real.exp (g r) - 1)) atTop (𝓝 b) := by
  have hz := unscale_limit g b hg
  have hc : ContinuousAt (dslope Real.exp 0) 0 :=
    continuousAt_dslope_same.2 (Real.hasDerivAt_exp 0).differentiableAt
  have hs : Tendsto (fun r => dslope Real.exp 0 (g r)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, dslope_same, (Real.hasDerivAt_exp 0).deriv, Real.exp_zero]
      using hc.tendsto.comp hz
  have ht := hg.mul hs
  simp only [mul_one] at ht
  apply ht.congr'
  filter_upwards with r
  have hds : g r * dslope Real.exp 0 (g r) = Real.exp (g r) - 1 := by
    simpa only [sub_zero, smul_eq_mul, Real.exp_zero] using sub_smul_dslope Real.exp 0 (g r)
  rw [mul_assoc, hds]

private lemma kernel_first_order (x : ℝ) :
    Tendsto (fun r : ℝ => r * ((1 + x ^ 2 / r) ^ (-(r + 1) / 2) -
      Real.exp (-(x ^ 2) / 2))) atTop
      (𝓝 (Real.exp (-(x ^ 2) / 2) * (x ^ 4 / 4 - x ^ 2 / 2))) := by
  have ht := (exp_first_order
    (fun r => -(r + 1) / 2 * Real.log (1 + x ^ 2 / r) + x ^ 2 / 2)
    (x ^ 4 / 4 - x ^ 2 / 2) (kernel_log_first_order x)).const_mul
    (Real.exp (-(x ^ 2) / 2))
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hb : 0 < 1 + x ^ 2 / r := by positivity
  rw [Real.rpow_def_of_pos hb]
  have he : Real.exp (-(x ^ 2) / 2) *
      Real.exp (-(r + 1) / 2 * Real.log (1 + x ^ 2 / r) + x ^ 2 / 2) =
      Real.exp (Real.log (1 + x ^ 2 / r) * (-(r + 1) / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    Real.exp (-(x ^ 2) / 2) *
        (r * (Real.exp (-(r + 1) / 2 * Real.log (1 + x ^ 2 / r) + x ^ 2 / 2) - 1)) =
        r * (Real.exp (-(x ^ 2) / 2) *
          Real.exp (-(r + 1) / 2 * Real.log (1 + x ^ 2 / r) + x ^ 2 / 2) -
          Real.exp (-(x ^ 2) / 2)) := by ring
    _ = _ := by rw [he]

private lemma density_first_order (x : ℝ) :
    Tendsto (fun r : ℝ => r * (studentTDensity r x - ProbabilityTheory.gaussianPDFReal 0 1 x))
      atTop (𝓝 (ProbabilityTheory.gaussianPDFReal 0 1 x * (x ^ 4 - 2 * x ^ 2 - 1) / 4)) := by
  have ht := (c_tendsto.mul (kernel_first_order x)).add
    (c_first_order.const_mul (Real.exp (-(x ^ 2) / 2)))
  convert ht using 1
  · ext r
    simp only [studentTDensity, ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one,
      sub_zero, c]
    ring_nf
  · simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    ring_nf

private lemma student_nonneg (r x : ℝ) (hr : 0 < r) : 0 ≤ studentTDensity r x := by
  change 0 ≤ c r * (1 + x ^ 2 / r) ^ (-(r + 1) / 2)
  exact mul_nonneg (c_pos r hr).le (Real.rpow_nonneg (by positivity) _)

private lemma student_measurable (r : ℝ) : Measurable (studentTDensity r) := by
  unfold studentTDensity
  fun_prop

private lemma student_lintegral (r : ℝ) (hr : 0 < r) :
    ∫⁻ x, ENNReal.ofReal (studentTDensity r x) = 1 := by
  have hG1 := Real.Gamma_pos_of_pos (by linarith : 0 < (r + 1) / 2)
  have hG2 := Real.Gamma_pos_of_pos (by linarith : 0 < r / 2)
  have hS := Real.sqrt_pos.2 (mul_pos hr Real.pi_pos)
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal
      ((1 + x ^ 2 / r) ^ (-(r + 1) / 2))) := by fun_prop
  have hc : 0 ≤ Real.Gamma ((r + 1) / 2) /
      (Real.sqrt (r * Real.pi) * Real.Gamma (r / 2)) := (c_pos r hr).le
  simp_rw [studentTDensity, ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul _ hm,
    show -(r + 1) / 2 = -((r + 1) / 2) by ring,
    ProbabilityTheory.lintegral_one_add_sq_div_rpow_neg hr (by linarith),
    ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_one]
  congr 1
  rw [show (r + 1) / 2 - 1 / 2 = r / 2 by ring]
  field_simp

private lemma student_integrable (r : ℝ) (hr : 0 < r) : Integrable (studentTDensity r) := by
  refine ⟨(student_measurable r).aestronglyMeasurable, ?_⟩
  change (∫⁻ x, ‖studentTDensity r x‖ₑ) < ∞
  simp_rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (student_nonneg r _ hr)]
  rw [student_lintegral r hr]
  simp

private lemma student_integral (r : ℝ) (hr : 0 < r) : ∫ x, studentTDensity r x = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => student_nonneg r x hr)
    (student_measurable r).aestronglyMeasurable, student_lintegral r hr]
  simp

private lemma kernel_lower (r x : ℝ) (hr : 0 < r) :
    Real.exp (-(x ^ 2) / 2) * (1 - x ^ 2 / (2 * r)) ≤
      (1 + x ^ 2 / r) ^ (-(r + 1) / 2) := by
  have hb : 0 < 1 + x ^ 2 / r := by positivity
  have hl := Real.log_le_sub_one_of_pos hb
  have hmul := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ (r + 1) / 2)
  have he : -(x ^ 2) / 2 - x ^ 2 / (2 * r) ≤
      Real.log (1 + x ^ 2 / r) * (-(r + 1) / 2) := by
    have hident : (r + 1) / 2 * (1 + x ^ 2 / r - 1) = x ^ 2 / 2 + x ^ 2 / (2 * r) := by
      field_simp
      ring
    rw [hident] at hmul
    linarith
  have hexp := Real.exp_le_exp.2 he
  rw [Real.exp_sub, ← Real.rpow_def_of_pos hb] at hexp
  have hlin := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(x ^ 2) / (2 * r)))
    (Real.exp_pos (-(x ^ 2) / 2)).le
  have heq : Real.exp (-(x ^ 2) / 2) / Real.exp (x ^ 2 / (2 * r)) =
      Real.exp (-(x ^ 2) / 2) * Real.exp (-(x ^ 2) / (2 * r)) := by
    rw [show -(x ^ 2) / (2 * r) = -(x ^ 2 / (2 * r)) by ring,
      Real.exp_neg, div_eq_mul_inv]
  rw [heq] at hexp
  convert hlin.trans hexp using 1
  ring

private lemma negative_part_bound (r x : ℝ) (hr : 0 < r) :
    r * (ProbabilityTheory.gaussianPDFReal 0 1 x - studentTDensity r x) ≤
      ProbabilityTheory.gaussianPDFReal 0 1 x * (1 / 4 + x ^ 2 / 2) := by
  have hC := c_first_order_upper r hr
  have hU := mul_le_mul_of_nonneg_left (kernel_lower r x hr) hr.le
  have he : r * (Real.exp (-(x ^ 2) / 2) * (1 - x ^ 2 / (2 * r))) =
      r * Real.exp (-(x ^ 2) / 2) - Real.exp (-(x ^ 2) / 2) * x ^ 2 / 2 := by
    field_simp
  rw [he] at hU
  have hU' : r * (Real.exp (-(x ^ 2) / 2) - (1 + x ^ 2 / r) ^ (-(r + 1) / 2)) ≤
      Real.exp (-(x ^ 2) / 2) * x ^ 2 / 2 := by linarith
  have h1 := mul_le_mul_of_nonneg_left hC (Real.exp_pos (-(x ^ 2) / 2)).le
  have h2 := mul_le_mul_of_nonneg_left hU' (c_pos r hr).le
  have h3 := mul_le_mul_of_nonneg_right (c_le_limit r hr)
    (by positivity : 0 ≤ Real.exp (-(x ^ 2) / 2) * x ^ 2 / 2)
  simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, studentTDensity]
  change r * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) -
    c r * (1 + x ^ 2 / r) ^ (-(r + 1) / 2)) ≤
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) * (1 / 4 + x ^ 2 / 2)
  nlinarith [h1, h2, h3]

private lemma normal_square_integrable :
    Integrable (fun x : ℝ => x ^ 2 * ProbabilityTheory.gaussianPDFReal 0 1 x) := by
  have hi := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (-1 : ℝ) < 2)
  convert hi.const_mul ((Real.sqrt (2 * Real.pi))⁻¹) using 1
  ext x
  simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Real.rpow_two]
  rw [show -(1 / 2 : ℝ) * x ^ 2 = -(x ^ 2) / 2 by ring]
  ring

private lemma bound_integrable :
    Integrable (fun x : ℝ => ProbabilityTheory.gaussianPDFReal 0 1 x * (1 / 4 + x ^ 2 / 2)) := by
  convert ((ProbabilityTheory.integrable_gaussianPDFReal 0 1).const_mul (1 / 4 : ℝ)).add
    (normal_square_integrable.const_mul (1 / 2 : ℝ)) using 1
  ext x
  dsimp only [Pi.add_apply]
  ring

private lemma tv_eq_negative_integral (r : ℝ) (hr : 0 < r) :
    tvStudentNormal r =
      ∫ x, max (ProbabilityTheory.gaussianPDFReal 0 1 x - studentTDensity r x) 0 := by
  have hf : Integrable
      (fun x => studentTDensity r x - ProbabilityTheory.gaussianPDFReal 0 1 x) := by
    simpa only [Pi.sub_def] using (student_integrable r hr).sub
      (ProbabilityTheory.integrable_gaussianPDFReal 0 1)
  have hm : Integrable (fun x => max
      (ProbabilityTheory.gaussianPDFReal 0 1 x - studentTDensity r x) 0) := by
    simpa only [Pi.sub_def] using ((ProbabilityTheory.integrable_gaussianPDFReal 0 1).sub
      (student_integrable r hr)).pos_part
  have heq (x : ℝ) : |studentTDensity r x - ProbabilityTheory.gaussianPDFReal 0 1 x| =
      (studentTDensity r x - ProbabilityTheory.gaussianPDFReal 0 1 x) +
        2 * max (ProbabilityTheory.gaussianPDFReal 0 1 x - studentTDensity r x) 0 := by
    rcases le_total (studentTDensity r x) (ProbabilityTheory.gaussianPDFReal 0 1 x) with h | h
    · rw [abs_of_nonpos (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]
      ring
    · rw [abs_of_nonneg (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]
      ring
  unfold tvStudentNormal
  simp_rw [heq]
  rw [integral_add hf (hm.const_mul 2), integral_const_mul, integral_sub
    (student_integrable r hr) (ProbabilityTheory.integrable_gaussianPDFReal 0 1),
    student_integral r hr, ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 (by norm_num)]
  ring

private lemma scaled_tv_eq_negative_integral (r : ℝ) (hr : 0 < r) :
    r * tvStudentNormal r = ∫ x, max (r *
      (ProbabilityTheory.gaussianPDFReal 0 1 x - studentTDensity r x)) 0 := by
  rw [tv_eq_negative_integral r hr, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_max_of_nonneg _ _ hr.le, mul_zero]

private lemma integral_limit :
    Tendsto (fun r : ℝ => r * tvStudentNormal r) atTop
      (𝓝 (∫ x, max (ProbabilityTheory.gaussianPDFReal 0 1 x * (1 + 2 * x ^ 2 - x ^ 4) / 4) 0)) := by
  have h_meas (r : ℝ) : AEStronglyMeasurable (fun x => max (r *
      (ProbabilityTheory.gaussianPDFReal 0 1 x - studentTDensity r x)) 0) := by
    exact ((((ProbabilityTheory.measurable_gaussianPDFReal 0 1).sub
      (student_measurable r)).const_mul r).max measurable_const).aestronglyMeasurable
  have h_bound : ∀ᶠ r : ℝ in atTop, ∀ᵐ x, ‖max (r *
      (ProbabilityTheory.gaussianPDFReal 0 1 x - studentTDensity r x)) 0‖ ≤
        ProbabilityTheory.gaussianPDFReal 0 1 x * (1 / 4 + x ^ 2 / 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (negative_part_bound r x hr)
      (mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x) (by positivity))
  have h_lim : ∀ᵐ x, Tendsto (fun r : ℝ => max (r *
      (ProbabilityTheory.gaussianPDFReal 0 1 x - studentTDensity r x)) 0) atTop
        (𝓝 (max (ProbabilityTheory.gaussianPDFReal 0 1 x * (1 + 2 * x ^ 2 - x ^ 4) / 4) 0)) := by
    filter_upwards with x
    have ht := (density_first_order x).neg.max (tendsto_const_nhds (x := (0 : ℝ)))
    convert ht using 1
    · ext r
      congr 1
      ring
    · congr 2
      ring
  have ht := tendsto_integral_filter_of_dominated_convergence
    (fun x => ProbabilityTheory.gaussianPDFReal 0 1 x * (1 / 4 + x ^ 2 / 2))
    (Eventually.of_forall h_meas) h_bound bound_integrable h_lim
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact (scaled_tv_eq_negative_integral r hr).symm

private lemma gaussian_derivative (x : ℝ) :
    HasDerivAt (ProbabilityTheory.gaussianPDFReal 0 1)
      (-x * ProbabilityTheory.gaussianPDFReal 0 1 x) x := by
  have ht := (((hasDerivAt_pow 2 x).neg.div_const 2).exp).const_mul
    ((Real.sqrt (2 * Real.pi))⁻¹)
  convert ht using 1
  · ext t
    simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Pi.neg_apply]
  · simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
      Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.neg_apply]
    ring

private lemma primitive_derivative (x : ℝ) :
    HasDerivAt (fun t => (t ^ 3 + t) * ProbabilityTheory.gaussianPDFReal 0 1 t / 4)
      (ProbabilityTheory.gaussianPDFReal 0 1 x * (1 + 2 * x ^ 2 - x ^ 4) / 4) x := by
  have ht := (((hasDerivAt_pow 3 x).add (hasDerivAt_id x)).mul (gaussian_derivative x)).div_const 4
  convert ht using 1
  · ext t
    simp only [Pi.add_apply, Pi.mul_apply, id_eq]
  · simp only [Pi.add_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub]
    ring

private lemma polynomial_sign (x : ℝ) :
    0 ≤ 1 + 2 * x ^ 2 - x ^ 4 ↔ |x| ≤ Real.sqrt (1 + Real.sqrt 2) := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs0 := Real.sqrt_nonneg (2 : ℝ)
  have hs1 : 1 ≤ Real.sqrt (2 : ℝ) := by nlinarith
  have ha := Real.sq_sqrt (by positivity : 0 ≤ 1 + Real.sqrt (2 : ℝ))
  have ha0 := Real.sqrt_nonneg (1 + Real.sqrt (2 : ℝ))
  rw [← sq_le_sq₀ (abs_nonneg x) ha0, sq_abs]
  constructor
  · intro hx
    by_contra hn
    have hx' : 1 + Real.sqrt 2 < x ^ 2 := by linarith
    have hmul := mul_pos (sub_pos.2 hx') (by nlinarith : 0 < x ^ 2 + Real.sqrt 2 - 1)
    nlinarith [hmul]
  · intro hx
    have hmul := mul_nonneg (by linarith : 0 ≤ 1 + Real.sqrt 2 - x ^ 2)
      (by nlinarith [sq_nonneg x] : 0 ≤ x ^ 2 + Real.sqrt 2 - 1)
    nlinarith [hmul]

private lemma limiting_integral :
    (∫ x, max (ProbabilityTheory.gaussianPDFReal 0 1 x * (1 + 2 * x ^ 2 - x ^ 4) / 4) 0) =
      ((Real.sqrt (1 + Real.sqrt 2)) ^ 3 + Real.sqrt (1 + Real.sqrt 2)) *
        ProbabilityTheory.gaussianPDFReal 0 1 (Real.sqrt (1 + Real.sqrt 2)) / 2 := by
  set a := Real.sqrt (1 + Real.sqrt 2) with ha_def
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have heq : (fun x : ℝ => max (ProbabilityTheory.gaussianPDFReal 0 1 x *
      (1 + 2 * x ^ 2 - x ^ 4) / 4) 0) = (Icc (-a) a).indicator
      (fun x => ProbabilityTheory.gaussianPDFReal 0 1 x * (1 + 2 * x ^ 2 - x ^ 4) / 4) := by
    ext x
    by_cases hx : x ∈ Icc (-a) a
    · have hP : 0 ≤ 1 + 2 * x ^ 2 - x ^ 4 := (polynomial_sign x).2 (abs_le.2 hx)
      rw [indicator_of_mem hx, max_eq_left]
      exact div_nonneg (mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x) hP)
        (by norm_num)
    · have hnx : ¬ |x| ≤ a := by simpa only [abs_le, mem_Icc] using hx
      have hP : 1 + 2 * x ^ 2 - x ^ 4 ≤ 0 := (lt_of_not_ge (mt (polynomial_sign x).1 hnx)).le
      rw [indicator_of_notMem hx, max_eq_right]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x) hP)
        (by norm_num)
  rw [heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self ha)]
  have hi : IntervalIntegrable (fun x => ProbabilityTheory.gaussianPDFReal 0 1 x *
      (1 + 2 * x ^ 2 - x ^ 4) / 4) volume (-a) a := by
    apply Continuous.intervalIntegrable
    unfold ProbabilityTheory.gaussianPDFReal
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => primitive_derivative x) hi]
  have hg : ProbabilityTheory.gaussianPDFReal 0 1 (-a) =
      ProbabilityTheory.gaussianPDFReal 0 1 a := by
    simp [ProbabilityTheory.gaussianPDFReal]
  rw [hg]
  ring

private lemma endpoint_constant :
    ((Real.sqrt (1 + Real.sqrt 2)) ^ 3 + Real.sqrt (1 + Real.sqrt 2)) *
      ProbabilityTheory.gaussianPDFReal 0 1 (Real.sqrt (1 + Real.sqrt 2)) / 2 =
        pinelisConstant := by
  set a := Real.sqrt (1 + Real.sqrt 2) with ha_def
  have hs : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ha : a ^ 2 = 1 + Real.sqrt 2 := Real.sq_sqrt (by positivity)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hnum : (a ^ 3 + a) ^ 2 = 2 * (7 + 5 * Real.sqrt 2) := by
    rw [show (a ^ 3 + a) ^ 2 = a ^ 2 * (a ^ 2 + 1) ^ 2 by ring, ha]
    have hm := congrArg (fun t : ℝ => Real.sqrt 2 * t) hs
    nlinarith [hm]
  have hphi : ProbabilityTheory.gaussianPDFReal 0 1 a ^ 2 =
      1 / (2 * Real.pi * Real.exp (1 + Real.sqrt 2)) := by
    simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), pow_two, ← Real.exp_add,
      show -(a ^ 2) / 2 + -(a ^ 2) / 2 = -(1 + Real.sqrt 2) by rw [ha]; ring,
      Real.exp_neg]
    field_simp
  have hprod : ((a ^ 3 + a) * ProbabilityTheory.gaussianPDFReal 0 1 a) ^ 2 =
      (7 + 5 * Real.sqrt 2) / (Real.pi * Real.exp (1 + Real.sqrt 2)) := by
    rw [mul_pow, hnum, hphi]
    field_simp
  have hpos : 0 ≤ (a ^ 3 + a) * ProbabilityTheory.gaussianPDFReal 0 1 a :=
    mul_nonneg (by positivity) (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 a)
  have hR : 0 ≤ (7 + 5 * Real.sqrt 2) / (Real.pi * Real.exp (1 + Real.sqrt 2)) := by positivity
  have hsqrt := Real.sq_sqrt hR
  have hval : (a ^ 3 + a) * ProbabilityTheory.gaussianPDFReal 0 1 a =
      Real.sqrt ((7 + 5 * Real.sqrt 2) / (Real.pi * Real.exp (1 + Real.sqrt 2))) := by
    nlinarith [Real.sqrt_nonneg ((7 + 5 * Real.sqrt 2) / (Real.pi * Real.exp (1 + Real.sqrt 2)))]
  rw [hval, pinelisConstant]

/-- **Pinelis's asymptotic for the distance between Student t and normal laws.** Let
$d_{TV}(t_r, Z) = \frac12\int|f_r - \varphi|$ be the total variation distance between Student's $t$
law with $r$ degrees of freedom (density $f_r$) and the standard normal law (density $\varphi$), and
$\kappa = \frac12\sqrt{(7 + 5\sqrt2)/(\pi e^{1+\sqrt2})} \approx 0.3164$. Then
$r\,d_{TV}(t_r, Z) \to \kappa$ as $r \to \infty$ (Pinelis, 2015, Theorem 1.2, (1.8):
$p\,d_{Ko}(p) \to C$ with $C = \kappa/2$ by (1.7), and $d_{TV}(t_r, Z) = 2\,d_{Ko}(r)$ by
Proposition 1.1(i), (1.4)).

Sources:
- Problem: AimPL: Stein's method and applications in high-dimensional statistics, Section 1, Problem 1.25, https://aimpl.org/steinhd/1/.
- Resolution: I. Pinelis, Exact bounds on the closeness between the Student and standard normal distributions, ESAIM: Probab. Stat. 19 (2015), 24-27 (full version arXiv:1101.3328), https://doi.org/10.1051/ps/2014014.
-/
public theorem tvStudentNormalAsymptotic_holds : tvStudentNormalAsymptotic := by
  have hval : (∫ x, max (ProbabilityTheory.gaussianPDFReal 0 1 x *
      (1 + 2 * x ^ 2 - x ^ 4) / 4) 0) = pinelisConstant :=
    limiting_integral.trans endpoint_constant
  simpa only [tvStudentNormalAsymptotic, hval] using integral_limit

end MathlibExt.Probability.StudentTNormalTotalVariationAIMProbabilityProblem25Wanted
