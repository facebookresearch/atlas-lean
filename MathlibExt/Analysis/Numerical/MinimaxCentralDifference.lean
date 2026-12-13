/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp derivative recovery from two noisy values

When the derivative is Lipschitz, reducing the central-difference radius reduces the bias but
amplifies measurement error. For two symmetric samples the sum of these bounds is the exact
worst-case error even among nonlinear estimators.
-/

public section

open Set intervalIntegral
open scoped NNReal

namespace MathlibExt.DifferentiationRecovery

private lemma abs_moments (x : ℝ) {h : ℝ} (hh : 0 < h) :
    (∫ t in x-h..x, |t - x|) = h^2/2 ∧ (∫ t in x..x+h, |t - x|) = h^2/2 := by
  have hl : x - h ≤ x := by linarith
  have hr : x ≤ x + h := by linarith
  have idi (a b : ℝ) : IntervalIntegrable (fun t : ℝ ↦ t) MeasureTheory.volume a b :=
    continuous_id.intervalIntegrable _ _
  constructor
  · calc
      _ = ∫ t in x-h..x, x - t := by
        apply integral_congr; rw [uIcc_of_le hl]; intro t ht
        change |t - x| = x - t; rw [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
      _ = _ := by
        rw [integral_sub (f := fun _ ↦ x) intervalIntegrable_const (idi _ _), integral_const,
          integral_id, smul_eq_mul]; ring
  · calc
      _ = ∫ t in x..x+h, t - x := by
        apply integral_congr; rw [uIcc_of_le hr]; intro t ht
        exact abs_of_nonneg (sub_nonneg.mpr ht.1)
      _ = _ := by
        rw [integral_sub (g := fun _ ↦ x) (idi _ _) intervalIntegrable_const, integral_const,
          integral_id, smul_eq_mul]; ring

/-- **The noisy central difference has a Lipschitz bias term and a noise term.**
Suppose $f:\mathbb R\to\mathbb R$ has derivative $g$, which is $K$-Lipschitz. For $h>0$ let
$u,v$ differ from the values at $x-h,x+h$, respectively, by at most $\delta$. Then the
absolute difference between $(v-u)/(2h)$ and $g(x)$ is at most $Kh/2+\delta/h$.

Source: proved here. Related: Jiří Lebl, *Basic Analysis I*, v6.3, §6.2, Exercise 6.2.21,
p. 245, https://www.jirka.org/ra/, on uniform convergence of functions and pointwise limits
of their derivatives. The noisy measurement estimate is separate. -/
theorem noisy_central_difference_bound {f g : ℝ → ℝ} {K : ℝ≥0} (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : LipschitzWith K g) {x h δ u v : ℝ} (hh : 0 < h)
    (hu : |u - f (x - h)| ≤ δ) (hv : |v - f (x + h)| ≤ δ) :
    |(v-u)/(2*h) - g x| ≤ K*h/2 + δ/h := by
  have hc : Continuous (fun t ↦ |t - x|) := (continuous_id.sub continuous_const).abs
  have hi (a b : ℝ) := hc.intervalIntegrable (μ := MeasureTheory.volume) a b
  obtain ⟨hl, hr⟩ := abs_moments x hh
  have hab : x-h ≤ x+h := by linarith
  have H := integral_mono_on (μ := MeasureTheory.volume) (f := fun t ↦ |g t - g x|)
    (g := fun t ↦ (K : ℝ) * |t - x|) hab
    ((hg.continuous.sub continuous_const).abs.intervalIntegrable _ _)
    ((hc.const_mul (K : ℝ)).intervalIntegrable _ _) (fun t _ ↦ hg.dist_le_mul t x)
  rw [integral_const_mul, ← integral_add_adjacent_intervals (hi (x-h) x) (hi x (x+h)), hl, hr] at H
  have bound := (intervalIntegral.abs_integral_le_integral_abs (f := fun t ↦ g t - g x) hab).trans H
  rw [integral_sub (hg.continuous.intervalIntegrable _ _) intervalIntegrable_const,
    integral_const, smul_eq_mul,
    integral_eq_sub_of_hasDerivAt (fun t _ ↦ hf t) (hg.continuous.intervalIntegrable _ _)] at bound
  have two : 0 < 2*h := by positivity
  rw [div_sub' (ne_of_gt two), abs_div, abs_of_pos two, div_le_iff₀ two]
  have e : ((K : ℝ)*h/2 + δ/h)*(2*h) = K*h^2 + 2*δ := by field_simp
  rw [e, abs_le]
  constructor <;> linarith [(abs_le.mp hu).1, (abs_le.mp hu).2, (abs_le.mp hv).1,
    (abs_le.mp hv).2, (abs_le.mp bound).1, (abs_le.mp bound).2]

/-- **The sharp worst-case error from two symmetric noisy samples.**
Fix a center $x$, a radius $h>0$, a noise bound $\delta\ge0$ and a derivative Lipschitz bound
$K\ge0$. Among all rules that estimate $f'(x)$ from real observations of $f(x-h)$ and $f(x+h)$
with absolute errors at most $\delta$, the least guaranteed absolute error on this class is
$Kh/2+\delta/h$.

Source: proved here. Compare Jiří Lebl, *Basic Analysis I*, v6.3, §6.2, Exercise 6.2.21,
p. 245, https://www.jirka.org/ra/. The exercise does not optimize estimators. -/
theorem isLeast_two_sample_derivative_error (K : ℝ≥0) (x : ℝ) {h δ : ℝ} (hh : 0 < h)
    (hδ : 0 ≤ δ) :
    IsLeast {e : ℝ | ∃ R : ℝ → ℝ → ℝ, ∀ (f g : ℝ → ℝ) (u v : ℝ),
      (∀ t, HasDerivAt f (g t) t) → LipschitzWith K g →
      |u - f (x-h)| ≤ δ → |v - f (x+h)| ≤ δ → |R u v - g x| ≤ e} (K*h/2 + δ/h) := by
  refine ⟨⟨fun u v ↦ (v-u)/(2*h), fun _ _ _ _ hf hg hu hv ↦
    noisy_central_difference_bound hf hg hh hu hv⟩, ?_⟩
  rintro e ⟨R, hR⟩
  let s := K*h/2 + δ/h
  let g (t : ℝ) := s - K * |t - x|
  let f (t : ℝ) := ∫ z in x..t, g z
  have hg : LipschitzWith K g := by
    apply LipschitzWith.of_dist_le_mul; intro t u
    simp only [Real.dist_eq]
    rw [show g t - g u = (K : ℝ) * (|u-x| - |t-x|) by dsimp [g]; ring,
      abs_mul, abs_of_nonneg K.coe_nonneg]
    apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
    simpa [sub_sub_sub_cancel_right, abs_sub_comm u t] using abs_abs_sub_abs_le_abs_sub (u-x) (t-x)
  have hf (t : ℝ) : HasDerivAt f (g t) t := (hg.continuous.integral_hasStrictDerivAt x t).hasDerivAt
  have ci : Continuous (fun t : ℝ ↦ (K : ℝ) * |t-x|) := by fun_prop
  have hi (a b : ℝ) := ci.intervalIntegrable (μ := MeasureTheory.volume) a b
  obtain ⟨hl, hr⟩ := abs_moments x hh
  have ep (a b : ℝ) : (∫ t in a..b, g t) = (b-a)*s - K*(∫ t in a..b, |t-x|) := by
    dsimp [g]; rw [integral_sub (f := fun _ ↦ s) intervalIntegrable_const (hi a b),
      integral_const_mul, integral_const, smul_eq_mul]
  have left : f (x-h) = -δ := by
    dsimp [f]; rw [integral_symm, ep, hl]; dsimp [s]; field_simp; ring
  have right : f (x+h) = δ := by
    dsimp [f]; rw [ep, hr]; dsimp [s]; field_simp; ring
  have center : g x = s := by simp [g]
  have H := hR f g 0 0 hf hg (by simp [left, abs_of_nonneg hδ]) (by simp [right, abs_of_nonneg hδ])
  have H' := hR (-f) (-g) 0 0 (fun t ↦ (hf t).neg) hg.neg
    (by simp [left, abs_of_nonneg hδ]) (by simp [right, abs_of_nonneg hδ])
  simp only [Pi.neg_apply, center, sub_neg_eq_add] at H H'
  change s ≤ e
  linarith [(abs_le.mp H).1, (abs_le.mp H').2]

/-- **There is a unique optimal positive radius for differentiation from noisy symmetric data.**
For $K,\delta>0$ and symmetric observations at distance $h>0$ from $x$, a rule can guarantee
absolute derivative error at most $\sqrt{2K\delta}$ for all real functions with $K$-Lipschitz
derivative and observation noise at most $\delta$ if and only if $h=\sqrt{2\delta/K}$.

Source: proved here. Related: Jiří Lebl, *Basic Analysis I*, v6.3, §6.2, Exercise 6.2.21,
p. 245, https://www.jirka.org/ra/. The optimal radius is not part of the exercise. -/
theorem achieves_optimal_error_iff_radius {K : ℝ≥0} (hK : 0 < K) (x : ℝ) {h δ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) :
    (∃ R : ℝ → ℝ → ℝ, ∀ (f g : ℝ → ℝ) (u v : ℝ), (∀ t, HasDerivAt f (g t) t) →
      LipschitzWith K g → |u - f (x-h)| ≤ δ → |v - f (x+h)| ≤ δ → |R u v - g x| ≤ √(2*K*δ)) ↔
      h = √(2*δ/K) := by
  let r := √(2*δ/K)
  have hk : 0 < (K : ℝ) := hK
  have rpos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have r₂ : r ^ 2 * K = 2 * δ := (eq_div_iff hk.ne').mp (Real.sq_sqrt (by positivity))
  have e : √(2*K*δ) = K*r := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hk.le rpos.le)).mp
    rw [Real.sq_sqrt (by positivity), mul_pow]
    linear_combination -(K : ℝ) * r₂
  have ident : (K*h/2 + δ/h - K*r)*(2*h) = K*(h-r)^2 := by
    field_simp
    linear_combination -r₂
  have H := isLeast_two_sample_derivative_error K x hh hδ.le
  constructor
  · intro ok
    have lower := H.2 ok
    rw [e] at lower
    by_contra ne
    have bad := mul_pos hk (sq_pos_of_ne_zero (sub_ne_zero.mpr (show h ≠ r from ne)))
    have le := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr lower) (by positivity : 0 ≤ 2*h)
    linarith
  · intro heq
    have heq' : h = r := heq
    rw [heq', sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero] at ident
    have heqv : K*h/2 + δ/h = √(2*K*δ) := by
      rw [e, heq']; exact sub_eq_zero.mp ((mul_eq_zero.mp ident).resolve_right (by positivity))
    obtain ⟨R, hR⟩ := H.1
    exact ⟨R, fun f g u v hf hg hu hv ↦ (hR f g u v hf hg hu hv).trans_eq heqv⟩

end MathlibExt.DifferentiationRecovery
