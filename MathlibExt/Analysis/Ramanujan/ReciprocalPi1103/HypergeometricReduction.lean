/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.ReciprocalPiSeries
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic

/-! # Hypergeometric reduction of the 1103 series

The coefficients, the termwise differential operator, and the conversion to the factorial series.
The degree-29 transformation is not assumed to be a proved Mathlib theorem.
-/

@[expose] public section

namespace Ramanujan1103

open MathlibExt.Analysis.Ramanujan
open scoped Topology

noncomputable def coeff (n : ℕ) : ℝ :=
  (ascPochhammer ℝ n).eval (1/4) * (ascPochhammer ℝ n).eval (1/2) *
    (ascPochhammer ℝ n).eval (3/4) / (n.factorial : ℝ)^3

noncomputable def series (x : ℝ) : ℝ := ∑' n : ℕ, coeff n * x ^ n

private theorem poch_le (n : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    (ascPochhammer ℝ n).eval a ≤ n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      mul_comm (n + 1 : ℝ)]
    exact mul_le_mul ih (by linarith) (by positivity) (by positivity)

private theorem coeff_abs_le (n : ℕ) : |coeff n| ≤ 1 := by
  have pos {a : ℝ} (h : 0 < a) : 0 < (ascPochhammer ℝ n).eval a := ascPochhammer_pos n a h
  have h₁ := pos (by norm_num : (0:ℝ) < 1/4)
  have h₂ := pos (by norm_num : (0:ℝ) < 1/2)
  have h₃ := pos (by norm_num : (0:ℝ) < 3/4)
  rw [coeff, abs_of_nonneg (by positivity), div_le_one (by positivity), pow_succ, sq]
  exact mul_le_mul (mul_le_mul (poch_le n (by norm_num) (by norm_num))
    (poch_le n (by norm_num) (by norm_num)) h₂.le (by positivity))
    (poch_le n (by norm_num) (by norm_num)) h₃.le (by positivity)

private theorem coeff_summable {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ => coeff n * x ^ n) := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg x) hx)
  intro n
  simpa [Real.norm_eq_abs, abs_mul, abs_pow] using
    (mul_le_mul_of_nonneg_right (coeff_abs_le n) (pow_nonneg (abs_nonneg x) n))

private noncomputable def dterm (n : ℕ) (x : ℝ) := coeff n * ((n : ℝ) * x ^ (n - 1))

private theorem monomial_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => coeff n * y ^ n) (dterm n x) x :=
  (hasDerivAt_pow n x).const_mul _

private theorem dterm_bound {r y : ℝ} (hr : 0 < r) (hy : y ∈ Set.Ioo 0 r) (n : ℕ) :
    ‖dterm n y‖ ≤ (r⁻¹) * ((n : ℝ) * r ^ n) := by
  cases n with
  | zero => simp [dterm]
  | succ k =>
    have hk : 0 ≤ (k.succ : ℝ) := Nat.cast_nonneg _
    simp only [dterm, Nat.succ_sub_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg hk,
      abs_pow, abs_of_pos hy.1]
    calc _ ≤ 1 * ((k.succ : ℝ) * r ^ k) :=
            mul_le_mul (coeff_abs_le k.succ)
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.1.le hy.2.le _) hk)
              (mul_nonneg hk (pow_nonneg hy.1.le _)) zero_le_one
      _ = _ := by rw [pow_succ]; field_simp

private theorem dterm_majorant {r : ℝ} (hr : 0 < r) (h1 : r < 1) :
    Summable (fun n : ℕ => r⁻¹ * ((n : ℝ) * r ^ n)) := by
  have hn : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hr]
  exact (hasSum_coe_mul_geometric_of_norm_lt_one hn).summable.mul_left _

private theorem local_radius {x : ℝ} (hx : 0 < x) (h1 : x < 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ x ∈ Set.Ioo 0 r :=
  ⟨(1+x)/2, by linarith, by linarith, hx, by linarith⟩

private theorem series_deriv {x : ℝ} (hx : 0 < x) (h1 : x < 1) :
    HasDerivAt series (∑' n : ℕ, dterm n x) x := by
  obtain ⟨r, hr, hr1, hxr⟩ := local_radius hx h1
  exact hasDerivAt_tsum_of_isPreconnected (dterm_majorant hr hr1) isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => monomial_deriv n y) (fun n y hy => dterm_bound hr hy n) hxr
    (coeff_summable (by rwa [abs_of_pos hx])) hxr

/-- The generating function is differentiable throughout the positive part of its convergence interval. -/
theorem series_deriv' {x : ℝ} (h : 0 < x) (hx : x < 1) :
    HasDerivAt series (deriv series x) x := (series_deriv h hx).differentiableAt.hasDerivAt

/-- Applying the linear operator `a + b x d/dx` multiplies the nth coefficient by `a + b n`. -/
private theorem hasSum_weighted {x : ℝ} (hx : 0 < x) (h1 : x < 1) (a b : ℝ) :
    HasSum (fun n : ℕ => (a + b * n) * coeff n * x ^ n)
      (a * series x + b * x * deriv series x) := by
  obtain ⟨r, hr, hr1, hxr⟩ := local_radius hx h1
  have hd : Summable (fun n : ℕ => dterm n x) := .of_norm_bounded (dterm_majorant hr hr1)
    (dterm_bound hr hxr)
  have h := ((coeff_summable (by rwa [abs_of_pos hx])).hasSum.mul_left a).add
    (hd.hasSum.mul_left (b * x))
  rw [(series_deriv hx h1).deriv]
  apply h.congr_fun
  intro n
  cases n <;> simp [dterm, pow_succ]; ring

/-- The exact sum of the scaled factorial series in terms of the generating function and its
first derivative, at the argument in Ramanujan's equation (44). -/
theorem hasSum_ramanujan1103_differential :
    let z : ℝ := 1 / 99 ^ 4
    HasSum (fun n : ℕ => (2 * Real.sqrt 2 / 9801) * ramanujan1103Term n)
      (2206 * Real.sqrt 2 / 9801 * series z +
        52780 * Real.sqrt 2 / 9801 * z * deriv series z) := by
  intro z
  apply (hasSum_weighted (x := z) (by norm_num [z]) (by norm_num [z])
    (2206 * Real.sqrt 2 / 9801) (52780 * Real.sqrt 2 / 9801)).congr_fun
  intro n
  rw [ramanujan1103Term_eq_pochhammer, show z ^ n = 1 / (99:ℝ) ^ (4 * n) by
    simp [z, pow_mul]]
  unfold coeff
  ring

end Ramanujan1103
