/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A real analytic reciprocal with finite Taylor radius

The imaginary part of a geometric series gives an explicit expansion of the reciprocal of
$1+x^2$ about any real center. At the origin this expansion has coefficient $(-1)^k$ in degree
$2k$ and zero in odd degrees.
-/

public section

open Filter Topology FormalMultilinearSeries

namespace Real

private lemma inv_sub_I_im (a : ℝ) : (((a : ℂ) - Complex.I)⁻¹).im = (1 + a ^ 2)⁻¹ := by
  simp [Complex.inv_im, Complex.normSq_apply, sq, add_comm]

/-- **An expansion of the reciprocal quadratic at a real center.** For real $a,h$ with
$|h|<\sqrt{1+a^2}$, put $d=(a-i)^{-1}$, where $i^2=-1$. The real series with terms
$\operatorname{Im}((-1)^n d^{n+1})h^n$, starting at $n=0$, sums to
$1/(1+(a+h)^2)$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis II*, v6.3,
§11.3, Exercise 11.3.2(a), p. 161, https://www.jirka.org/ra/. The coefficient formula and the
explicit interval are derived here in answering the exercise. -/
theorem hasSum_inv_one_add_sq_at_center {a h : ℝ} (hh : |h| < √(1 + a ^ 2)) :
    HasSum (fun n : ℕ ↦ (((-1 : ℂ) ^ n * ((a : ℂ) - Complex.I)⁻¹ ^ (n + 1)).im * h ^ n))
      (1 + (a + h) ^ 2)⁻¹ := by
  let z : ℂ := (a : ℂ) - Complex.I
  have hz : z ≠ 0 := by
    intro heq
    simpa [z] using congrArg Complex.im heq
  have hz' : z + (h : ℂ) ≠ 0 := by
    intro heq
    simpa [z] using congrArg Complex.im heq
  have hn : ‖z‖ = √(1 + a ^ 2) := by
    simp [z, Complex.norm_def, Complex.normSq_apply, sq, add_comm]
  have hr : ‖-(h : ℂ) / z‖ < 1 := by
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      div_lt_one (norm_pos_iff.mpr hz), hn]
    exact hh
  have hs := Complex.imCLM.hasSum ((hasSum_geometric_of_norm_lt_one hr).mul_left z⁻¹)
  have hval : z⁻¹ * (1 - -(h : ℂ) / z)⁻¹ = (((a + h : ℝ) : ℂ) - Complex.I)⁻¹ := by
    push_cast
    rw [show (a : ℂ) + h - Complex.I = z + h by dsimp [z]; ring]
    field_simp [hz, hz']
    ring
  rw [hval] at hs
  change HasSum (fun n : ℕ ↦ (z⁻¹ * (-(h : ℂ) / z) ^ n).im) _ at hs
  rw [← inv_sub_I_im (a + h)]
  refine hs.congr_fun fun n ↦ ?_
  have heq : z⁻¹ * (-(h : ℂ) / z) ^ n =
      ((-1 : ℂ) ^ n * z⁻¹ ^ (n + 1)) * ((h ^ n : ℝ) : ℂ) := by
    push_cast
    rw [div_eq_mul_inv, mul_pow, show -(h : ℂ) = (-1 : ℂ) * h by ring, mul_pow, pow_succ]
    ring
  rw [heq]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, z]

/-- **The coefficient series of the reciprocal quadratic on a real ball.** Given a real center
$a$, write $d=(a-i)^{-1}$, where $i^2=-1$. The power series with real coefficients
$c_n=\operatorname{Im}((-1)^n d^{n+1})$, for $n\ge0$, has radius at least $\sqrt{1+a^2}$.
It represents $x\mapsto 1/(1+x^2)$ about $a$ throughout $|x-a|<\sqrt{1+a^2}$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis II*, v6.3,
§11.3, Exercise 11.3.2(a), p. 161, https://www.jirka.org/ra/. The exercise asks for an expansion
at every real center; the coefficient formula and the lower bound on the radius are derived here. -/
theorem hasFPowerSeriesOnBall_inv_one_add_sq (a : ℝ) :
    HasFPowerSeriesOnBall (fun x : ℝ ↦ (1 + x ^ 2)⁻¹)
      (ofScalars ℝ fun n ↦ (((-1 : ℂ) ^ n) * ((a : ℂ) - Complex.I)⁻¹ ^ (n + 1)).im)
      a ‖(a : ℂ) - Complex.I‖₊ := by
  let z : ℂ := (a : ℂ) - Complex.I
  have hz : z ≠ 0 := by
    intro heq
    simpa [z] using congrArg Complex.im heq
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  refine ⟨?_, by exact_mod_cast (show 0 < ‖z‖₊ from hr), fun {h} hh ↦ ?_⟩
  · apply FormalMultilinearSeries.le_radius_of_bound _ ‖z‖⁻¹
    intro n
    rw [ofScalars_norm, Real.norm_eq_abs]
    calc
      _ ≤ ‖(-1 : ℂ) ^ n * z⁻¹ ^ (n + 1)‖ * ‖z‖ ^ n :=
        mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm _) (by positivity)
      _ = ‖z‖⁻¹ := by
        simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_inv, pow_succ]
        field_simp
        rw [← mul_pow]
        simp [hr.ne']
  · have hn : ‖z‖ = √(1 + a ^ 2) := by
      simp [z, Complex.norm_def, Complex.normSq_apply, sq, add_comm]
    have hh' : |h| < ‖z‖ := by simpa [Metric.eball_coe, Real.dist_eq, z] using hh
    simpa only [ofScalars_apply_eq, smul_eq_mul] using hasSum_inv_one_add_sq_at_center (hn ▸ hh')

private noncomputable def reciprocalQuadraticOrigin : FormalMultilinearSeries ℝ ℝ ℝ :=
  ofScalars ℝ fun n ↦ if Even n then (-1 : ℝ) ^ (n / 2) else 0

private lemma origin_norm_le (n : ℕ) : ‖reciprocalQuadraticOrigin n‖ ≤ 1 := by
  simp only [reciprocalQuadraticOrigin, ofScalars_norm]
  split <;> simp

private lemma one_le_origin_radius : 1 ≤ reciprocalQuadraticOrigin.radius := by
  exact reciprocalQuadraticOrigin.le_radius_of_bound 1 (r := 1) fun n ↦ by
    simpa using origin_norm_le n

private lemma origin_hasSeries : HasFPowerSeriesOnBall (fun x : ℝ ↦ (1 + x ^ 2)⁻¹)
    reciprocalQuadraticOrigin 0 1 := by
  refine ⟨one_le_origin_radius, zero_lt_one, fun {x} hx ↦ ?_⟩
  have hx' : |x| < 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal] at hx
    simpa [Real.dist_eq] using hx
  simp only [reciprocalQuadraticOrigin, ofScalars_apply_eq, smul_eq_mul, zero_add]
  have hq : |-(x ^ 2)| < 1 := by
    rw [abs_neg, abs_pow]
    simpa using pow_lt_one₀ (abs_nonneg x) hx' (by decide : 2 ≠ 0)
  have he := hasSum_geometric_of_abs_lt_one hq
  have hterms : ∀ k : ℕ, ((if Even (2 * k) then (-1 : ℝ) ^ ((2 * k) / 2) else 0) *
      x ^ (2 * k)) = (-(x ^ 2)) ^ k := by
    intro k
    simp [pow_mul, ← mul_pow]
  have he' := he.congr_fun hterms
  have ho : HasSum (fun k : ℕ ↦ (if Even (2 * k + 1) then (-1 : ℝ) ^ ((2 * k + 1) / 2) else 0) *
      x ^ (2 * k + 1)) 0 := by simp
  simpa using HasSum.even_add_odd (f := fun n ↦
    (if Even n then (-1 : ℝ) ^ (n / 2) else 0) * x ^ n) he' ho

/-- **Taylor radius of the reciprocal quadratic at zero.** Any real power series representing
$x\mapsto 1/(1+x^2)$ on a neighborhood of zero and centered there has radius of convergence $1$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis II*, v6.3,
§11.3, Exercise 11.3.2(b), p. 161, https://www.jirka.org/ra/. The problem specifies the
expansion at zero; the formulation for any series representing the same germ is derived here. -/
theorem radius_eq_one_of_hasFPowerSeriesAt_inv_one_add_sq {p : FormalMultilinearSeries ℝ ℝ ℝ}
    (hp : HasFPowerSeriesAt (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) p 0) : p.radius = 1 := by
  rw [hp.eq_formalMultilinearSeries origin_hasSeries.hasFPowerSeriesAt]
  refine le_antisymm (le_of_not_gt fun h ↦ ?_) one_le_origin_radius
  have hs := reciprocalQuadraticOrigin.summable_norm_mul_pow (r := 1) h
  have ht := hs.tendsto_atTop_zero.comp (show StrictMono (fun k : ℕ ↦ 2 * k) from by
    intro i j hij; dsimp; omega).tendsto_atTop
  simp [Function.comp_def, reciprocalQuadraticOrigin] at ht

end Real
