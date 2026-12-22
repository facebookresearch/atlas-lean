/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A primitive of the reciprocal-phase sine at the origin -/

public section

open Set MeasureTheory Filter intervalIntegral
open scoped Topology Interval

namespace Real

private lemma intervalIntegrable_sineInv (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => sin t⁻¹) volume a b := by
  rw [intervalIntegrable_iff]
  exact Integrable.mono (intervalIntegrable_iff.mp (intervalIntegrable_const (μ := volume)
    (a := a) (b := b) (c := (1 : ℝ)))) (measurable_sin.comp measurable_inv).aestronglyMeasurable
    (Eventually.of_forall fun t => by
      simpa only [norm_one, Real.norm_eq_abs] using abs_sin_le_one t⁻¹)

private lemma remove_value (a b c : ℝ) :
    (∫ t in a..b, Function.update (fun u : ℝ => sin u⁻¹) 0 c t) = ∫ t in a..b, sin t⁻¹ := by
  apply intervalIntegral.integral_congr_ae
  have hn : ∀ᵐ t : ℝ, t ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [hn] with t ht _ using Function.update_of_ne ht _ _

private lemma flat_of_quadratic_bound {f : ℝ → ℝ} (hf : f 0 = 0)
    (h : ∀ t : ℝ, |t| < 1 → |f t| ≤ 5 * |t| ^ 2) : HasDerivAt f 0 0 := by
  apply hasDerivAt_iff_isLittleO.mpr
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  refine Metric.eventually_nhds_iff.mpr ⟨min 1 (ε / 5), lt_min one_pos (by positivity), ?_⟩
  intro t ht
  rw [Real.dist_eq, sub_zero, lt_min_iff] at ht
  simp only [hf, sub_zero, smul_zero, Real.norm_eq_abs]
  have hεt : 5 * |t| ≤ ε := by linarith [ht.2]
  exact (h t ht.1).trans (by nlinarith [mul_le_mul_of_nonneg_right hεt (abs_nonneg t)])

private noncomputable def approx (t : ℝ) := t ^ 2 * cos t⁻¹ + 2 * t ^ 3 * sin t⁻¹

private lemma deriv_approx (t : ℝ) :
    HasDerivAt approx (sin t⁻¹ + 6 * t ^ 2 * sin t⁻¹) t := by
  by_cases ht : t = 0
  · subst t
    simp only [inv_zero, sin_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    apply flat_of_quadratic_bound (by simp [approx])
    intro u hu
    calc
      |approx u| ≤ |u ^ 2 * cos u⁻¹| + |2 * u ^ 3 * sin u⁻¹| := abs_add_le _ _
      _ = |u| ^ 2 * |cos u⁻¹| + 2 * |u| ^ 3 * |sin u⁻¹| := by
        rw [abs_mul, abs_mul (2 * u ^ 3), abs_mul (2 : ℝ), abs_pow, abs_pow]
        norm_num
      _ ≤ |u| ^ 2 * 1 + 2 * |u| ^ 3 * 1 := by
        gcongr <;> first | exact abs_sin_le_one _ | exact abs_cos_le_one _
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hu.le (sq_nonneg |u|)]
  · have h₁ := (hasDerivAt_pow 2 t).mul (hasDerivAt_inv ht).cos
    have h₂ := ((hasDerivAt_pow 3 t).const_mul 2).mul (hasDerivAt_inv ht).sin
    apply (h₁.add h₂).congr_deriv
    field_simp [ht]; ring

/-- **Quadratic oscillation of the reciprocal-sine primitive.** Fix real $c$ and let $s_c(t)$
be $\sin(1/t)$ for $t\ne0$ and $c$ at zero. If $F_c(x)=\int_0^x s_c(t)\,dt$, then for every
real $x$ one has $|F_c(x)-x^2\cos(1/x)|\le4|x|^3$. At zero the quadratic term is zero.

Source: proved here. Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/), v6.3, §5.3,
Exercise 5.3.11, p. 206, asks for integrability and the integral on $[-1,1]$, not for this
expansion at zero. -/
theorem abs_integral_sin_inv_sub_quadratic (c x : ℝ) :
    |(∫ t in (0 : ℝ)..x, Function.update (fun u : ℝ => sin u⁻¹) 0 c t) - x ^ 2 * cos x⁻¹| ≤
      4 * |x| ^ 3 := by
  rw [remove_value]
  have hi := intervalIntegrable_sineInv 0 x
  have hj : IntervalIntegrable (fun t : ℝ => 6 * t ^ 2 * sin t⁻¹) volume 0 x :=
    hi.continuousOn_mul (by fun_prop)
  have he := integral_eq_sub_of_hasDerivAt (a := 0) (b := x) (fun t _ => deriv_approx t) (hi.add hj)
  rw [integral_add hi hj] at he
  simp only [approx, inv_zero, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0),
    zero_mul, mul_zero, add_zero, sub_zero] at he
  have hJ := norm_integral_le_abs_of_norm_le (a := 0) (b := x) (μ := volume)
    (f := fun t : ℝ => 6 * t ^ 2 * sin t⁻¹) (g := fun t : ℝ => 6 * t ^ 2)
    (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 6 * t ^ 2)]
      exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _))
    ((continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _)
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_pow] at hJ
  have hJ' : |∫ t in (0 : ℝ)..x, 6 * t ^ 2 * sin t⁻¹| ≤ 2 * |x| ^ 3 := by
    convert hJ using 1
    norm_num [abs_mul, abs_div, abs_pow]; ring
  have hB : |2 * x ^ 3 * sin x⁻¹| ≤ 2 * |x| ^ 3 := by
    simp only [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)
  have hd : (∫ t in (0 : ℝ)..x, sin t⁻¹) - x ^ 2 * cos x⁻¹ =
      2 * x ^ 3 * sin x⁻¹ - (∫ t in (0 : ℝ)..x, 6 * t ^ 2 * sin t⁻¹) := by linarith only [he]
  rw [hd]
  have htri := abs_sub_le (2 * x ^ 3 * sin x⁻¹) 0 (∫ t in (0 : ℝ)..x, 6 * t ^ 2 * sin t⁻¹)
  simp only [sub_zero, zero_sub, abs_neg] at htri
  linarith only [htri, hB, hJ']

/-- **The primitive differentiates through the oscillatory singularity.** For a real $c$,
set $s_c(t)=\sin(1/t)$ for $t\ne0$ and $s_c(0)=c$. The function $x\mapsto\int_0^x s_c(t)\,dt$
has derivative $\sin(1/x)$ at every nonzero $x$ and derivative zero at zero, independently of $c$.

Source: proved here. Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/), v6.3, §5.3,
Exercise 5.3.11, p. 206, allows any assigned value at zero in the integration problem;
the derivative of the primitive at that point is derived here. -/
theorem hasDerivAt_integral_sin_inv (c x : ℝ) :
    HasDerivAt (fun y => ∫ t in (0 : ℝ)..y, Function.update (fun u : ℝ => sin u⁻¹) 0 c t)
      (sin x⁻¹) x := by
  by_cases hx : x = 0
  · subst x; simp only [inv_zero, sin_zero]
    apply flat_of_quadratic_bound (by simp)
    intro t ht
    have h := abs_integral_sin_inv_sub_quadratic c t
    have hq : |t ^ 2 * cos t⁻¹| ≤ |t| ^ 2 := by
      rw [abs_mul, abs_pow]; exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
    have htri := abs_sub_le (∫ u in (0 : ℝ)..t, Function.update (fun v : ℝ => sin v⁻¹) 0 c u)
      (t ^ 2 * cos t⁻¹) 0
    simp only [sub_zero] at htri
    nlinarith [mul_le_mul_of_nonneg_right ht.le (sq_nonneg |t|)]
  · simp_rw [remove_value]
    apply integral_hasDerivAt_right (intervalIntegrable_sineInv 0 x)
      (measurable_sin.comp measurable_inv).stronglyMeasurable.stronglyMeasurableAtFilter
    exact continuous_sin.continuousAt.comp (continuousAt_inv₀ hx)

end Real
