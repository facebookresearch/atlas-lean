/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp

/-!
# From natural means to logarithmic means
-/

open Filter Finset Asymptotics
open scoped Topology
namespace ArithmeticFunction

private noncomputable def avg (f : ℕ → ℂ) (n : ℕ) := (∑ i ∈ range n, f (i+1)) / n
private noncomputable def w (i : ℕ) : ℝ := ((i : ℝ)+1)⁻¹
private noncomputable def H (n : ℕ) : ℝ := ∑ i ∈ range n, w i

private lemma summation (f : ℕ → ℂ) (n : ℕ) :
    ∑ i ∈ range n, f (i+1) / ((i : ℂ)+1) = avg f n + ∑ i ∈ range n, w i • avg f i := by
  have hA (k : ℕ) : avg f k * k = ∑ i ∈ range k, f (i+1) := by
    cases k with
    | zero => simp [avg]
    | succ k => exact div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero k)
  induction n with
  | zero => simp [avg]
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ (f := fun i => w i • avg f i)]
    have he := hA (n+1)
    rw [sum_range_succ, ← hA, Nat.cast_add, Nat.cast_one] at he
    simp only [w, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_one, div_eq_inv_mul]
    have hne : (n : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp [hne]; linear_combination -he

/-- **A natural mean implies the same logarithmic mean.** For any complex sequence on the
positive integers, if $N^{-1}\sum_{n\le N}f(n)\to\alpha$, then
$(\log N)^{-1}\sum_{n\le N}f(n)/n\to\alpha$. The sequence itself need not be bounded.

Source: posed as an exercise in T. Tao, [*254A, Notes 1: Elementary multiplicative number theory*](https://terrytao.wordpress.com/2014/11/23/254a-notes-1-elementary-multiplicative-number-theory/), §1, Exercise 6. -/
public theorem logarithmic_mean_of_natural_mean (f : ℕ → ℂ) (α : ℂ)
    (ha : Tendsto (fun N : ℕ => (∑ i ∈ range N, f (i + 1)) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (Real.log N)⁻¹ • ∑ i ∈ range N, f (i + 1) / ((i : ℂ) + 1))
      atTop (𝓝 α) := by
  change Tendsto (avg f) atTop (𝓝 α) at ha
  let L (n : ℕ) := Real.log n
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have harm (n : ℕ) : H n = (harmonic n : ℝ) := by simp [H, w, harmonic]
  have hdiff : Tendsto (fun n => H n - L n) atTop (𝓝 Real.eulerMascheroniConstant) := by
    simpa only [harm, L] using Real.tendsto_harmonic_sub_log
  have hH : Tendsto H atTop atTop := by
    simpa using hdiff.add_atTop hL
  have ratio : Tendsto (fun n => H n / L n) atTop (𝓝 1) := by
    have h' := (hdiff.div_atTop hL).add (tendsto_const_nhds (x := (1:ℝ)))
    rw [zero_add] at h'
    apply h'.congr'
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']; ring
  let E (n : ℕ) := ∑ i ∈ range n, w i • (avg f i - α)
  have small : (fun i => w i • (avg f i - α)) =o[atTop] w := by
    simpa only [smul_eq_mul, Pi.one_apply, mul_one] using
      (isBigO_refl w atTop).smul_isLittleO
        ((isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 ha))
  have hE : E =o[atTop] H := small.sum_range (fun i => by dsimp [w]; positivity) hH
  have er : Tendsto (fun n => (H n)⁻¹ • E n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    convert hE.norm_left.tendsto_div_nhds_zero using 1
    ext n; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (by dsimp [H,w]; positivity)]
    ring
  have hmain := ratio.smul (er.add (tendsto_const_nhds (x := α)))
  have hedge := (tendsto_inv_atTop_zero.comp hL).smul ha
  have ht := hedge.add hmain
  simp only [zero_smul, zero_add, one_smul] at ht
  apply ht.congr'
  filter_upwards [hH.eventually_gt_atTop 0] with n hn
  rw [summation, smul_add, smul_add, smul_smul]
  dsimp only [E, H, L] at *
  rw [show (∑ i ∈ range n, w i) / Real.log n * (∑ i ∈ range n, w i)⁻¹ = (Real.log n)⁻¹ by
    rw [div_eq_mul_inv]; field_simp [hn.ne']]
  simp_rw [smul_sub, sum_sub_distrib, ← sum_smul]
  rw [smul_sub]; simp only [smul_smul, div_eq_inv_mul, Function.comp_apply]; abel

end ArithmeticFunction
