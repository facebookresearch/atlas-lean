/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import MathlibExt.Analysis.SpecialFunctions.JacobiThetaTwoProduct

/-!
# Zeros of the Jacobi theta function

For `τ` in the upper half-plane, Mathlib's Jacobi theta function
`jacobiTheta₂ z τ = ∑ₙ exp (2πinz + πin²τ)` vanishes exactly at the points
`z = (1 + τ) / 2 + m + nτ` with `m, n ∈ ℤ` (`jacobiTheta₂_eq_zero_iff`), and every zero is simple:
the `z`-derivative `jacobiTheta₂'` does not vanish there
(`jacobiTheta₂'_ne_zero_of_jacobiTheta₂_eq_zero`), so the analytic order of `z ↦ jacobiTheta₂ z τ`
at a zero is `1` (`analyticOrderAt_jacobiTheta₂_eq_one`). Moreover, a ratio
`(∏ i, jacobiTheta₂ (z - a i) τ) / ∏ i, jacobiTheta₂ (z - b i) τ` of products of translates is
invariant under `z ↦ z + 1`, and under `z ↦ z + τ` when `∑ a - ∑ b ∈ ℤ`
(`jacobiTheta₂_prod_div_prod_add_left`, `jacobiTheta₂_prod_div_prod_add_left'`).

Both statements come from Jacobi's triple product (ATLAS's `jacobiTheta₂_eq_tprod`):
`jacobiTheta₂ z τ` is the product over `n ∈ ℕ` of
`(1 - q^{2n+2}) (1 + q^{2n+1} e^{2πiz}) (1 + q^{2n+1} e^{-2πiz})` with `q = e^{πiτ}`. The three
partial products converge absolutely, so the product vanishes exactly when one factor does, which
gives the zero set. At `z₀ = (1 + τ) / 2` exactly one factor vanishes, and it vanishes simply,
while the product of the others is a nonvanishing holomorphic function near `z₀` (a locally
uniform limit of holomorphic functions); hence `jacobiTheta₂' z₀ τ ≠ 0`. The quasi-periodicity of
`jacobiTheta₂` and `jacobiTheta₂'` in `z` carries this to all zeros.

## Main declarations

* `jacobiTheta₂_eq_zero_iff`: the zero set of `z ↦ jacobiTheta₂ z τ`.
* `jacobiTheta₂_one_add_div_two`: `jacobiTheta₂ ((1 + τ) / 2) τ = 0`.
* `jacobiTheta₂'_ne_zero_of_jacobiTheta₂_eq_zero`, `analyticOrderAt_jacobiTheta₂_eq_one`: the zeros
  are simple.
* `jacobiTheta₂_prod_div_prod_add_left`, `jacobiTheta₂_prod_div_prod_add_left'`: theta ratios are
  invariant under `z ↦ z + 1`, and balanced ones under `z ↦ z + τ`.

## References

* R. Miranda, *Algebraic Curves and Riemann Surfaces*, Graduate Studies in Mathematics 5, AMS
  (1995), Chapter II, §2: the zeros of the theta function (in the discussion before
  Proposition 2.7), and the periodicity part of Proposition 2.7.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Complex Filter Topology
open scoped Real

namespace JacobiThetaZeros

/-! ### The factors of the triple product -/

/-- `q ^ (2n+2)` with `q = e^{πiτ}`. -/
private noncomputable def tripleA (τ : ℂ) (n : ℕ) : ℂ := cexp (2 * π * I * (n + 1) * τ)

/-- `q ^ (2n+1) e^{2πiz}`. -/
private noncomputable def tripleB (τ z : ℂ) (n : ℕ) : ℂ :=
  cexp (π * I * (2 * n + 1) * τ + 2 * π * I * z)

/-- `q ^ (2n+1) e^{-2πiz}`. -/
private noncomputable def tripleC (τ z : ℂ) (n : ℕ) : ℂ :=
  cexp (π * I * (2 * n + 1) * τ - 2 * π * I * z)

/-- The ratio `e^{-2π Im τ}` of the geometric bounds. -/
private noncomputable def qRatio (τ : ℂ) : ℝ := Real.exp (-2 * π * τ.im)

private theorem r_nonneg (τ : ℂ) : 0 ≤ qRatio τ := (Real.exp_pos _).le

private theorem r_lt_one {τ : ℂ} (hτ : 0 < τ.im) : qRatio τ < 1 := by
  rw [qRatio, Real.exp_lt_one_iff]
  have := Real.pi_pos
  nlinarith

private theorem norm_fa (τ : ℂ) (n : ℕ) : ‖tripleA τ n‖ = qRatio τ * qRatio τ ^ n := by
  rw [tripleA, norm_exp, qRatio, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  simp [mul_re, mul_im]
  ring

private theorem norm_fb (τ z : ℂ) (n : ℕ) :
    ‖tripleB τ z n‖ = Real.exp (-π * τ.im - 2 * π * z.im) * qRatio τ ^ n := by
  rw [tripleB, norm_exp, qRatio, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  simp [mul_re, mul_im]
  ring

private theorem norm_fc (τ z : ℂ) (n : ℕ) :
    ‖tripleC τ z n‖ = Real.exp (-π * τ.im + 2 * π * z.im) * qRatio τ ^ n := by
  rw [tripleC, norm_exp, qRatio, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  simp [mul_re, mul_im]
  ring

private theorem summable_const_mul_r_pow {τ : ℂ} (hτ : 0 < τ.im) (C : ℝ) :
    Summable fun n : ℕ => C * qRatio τ ^ n :=
  (summable_geometric_of_lt_one (r_nonneg τ) (r_lt_one hτ)).mul_left C

private theorem summable_norm_fa {τ : ℂ} (hτ : 0 < τ.im) : Summable fun n => ‖-tripleA τ n‖ := by
  simpa [norm_fa] using summable_const_mul_r_pow hτ (qRatio τ)

private theorem summable_norm_fb {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Summable fun n => ‖tripleB τ z n‖ := by
  simpa [norm_fb] using summable_const_mul_r_pow hτ _

private theorem summable_norm_fc {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Summable fun n => ‖tripleC τ z n‖ := by
  simpa [norm_fc] using summable_const_mul_r_pow hτ _

private theorem one_add_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 + w ≠ 0 := by
  intro h
  rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hw
  exact lt_irrefl _ hw

/-- The triple product as a product of three infinite products. -/
private theorem jacobiTheta₂_eq_mul_tprod {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta₂ z τ = (∏' n, (1 + -tripleA τ n)) * (∏' n, (1 + tripleB τ z n)) *
      ∏' n, (1 + tripleC τ z n) := by
  have ha := multipliable_one_add_of_summable (summable_norm_fa hτ)
  have hb := multipliable_one_add_of_summable (summable_norm_fb hτ z)
  have hc := multipliable_one_add_of_summable (summable_norm_fc hτ z)
  rw [jacobiTheta₂_eq_tprod z τ hτ, ← ha.tprod_mul hb, ← (ha.mul hb).tprod_mul hc]
  refine tprod_congr fun n => ?_
  simp only [tripleA, tripleB, tripleC, ← sub_eq_add_neg]

private theorem tprod_ne_zero_iff {f : ℕ → ℂ} (hf : Summable fun n => ‖f n‖) :
    ¬ (∏' n, (1 + f n) = 0) ↔ ∀ n, 1 + f n ≠ 0 :=
  ⟨fun h n hn => h (tprod_of_exists_eq_zero ⟨n, hn⟩),
    fun h => tprod_one_add_ne_zero_of_summable h hf⟩

/-- `1 + e^w = 0` if and only if `w = πi (2k + 1)` for some integer `k`. -/
private theorem one_add_exp_eq_zero_iff {w : ℂ} :
    1 + cexp w = 0 ↔ ∃ k : ℤ, w = π * I * (2 * k + 1) := by
  rw [add_eq_zero_iff_eq_neg']
  constructor
  · intro h
    have h1 : cexp (w - π * I) = 1 := by rw [exp_sub, h, exp_pi_mul_I]; ring_nf
    obtain ⟨k, hk⟩ := exp_eq_one_iff.mp h1
    exact ⟨k, by linear_combination hk⟩
  · rintro ⟨k, rfl⟩
    rw [show π * I * (2 * k + 1) = k * (2 * π * I) + π * I by ring, exp_add,
      exp_int_mul_two_pi_mul_I, one_mul, exp_pi_mul_I]

private theorem r_mul_r_pow_lt_one {τ : ℂ} (hτ : 0 < τ.im) (n : ℕ) :
    qRatio τ * qRatio τ ^ n < 1 := by
  have hr := r_lt_one hτ
  have hr0 := r_nonneg τ
  nlinarith [pow_le_one₀ (n := n) hr0 hr.le, pow_nonneg hr0 n]

private theorem tprod_fa_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : ∏' n, (1 + -tripleA τ n) ≠ 0 :=
  (tprod_ne_zero_iff (summable_norm_fa hτ)).mpr fun n => one_add_ne_zero_of_norm_lt_one (by
    rw [norm_neg, norm_fa]
    exact r_mul_r_pow_lt_one hτ n)

private theorem pi_I_ne_zero : (π : ℂ) * I ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero

end JacobiThetaZeros

open JacobiThetaZeros

/-! ### The zero set -/

/-- **The zeros of the Jacobi theta function.** For `τ` with `0 < Im τ`, `jacobiTheta₂ z τ = 0`
if and only if `z = (1 + τ) / 2 + m + nτ` for some integers `m` and `n`. -/
theorem jacobiTheta₂_eq_zero_iff {τ : ℂ} (hτ : 0 < τ.im) {z : ℂ} :
    jacobiTheta₂ z τ = 0 ↔ ∃ m n : ℤ, z = (1 + τ) / 2 + m + n * τ := by
  have hπI := pi_I_ne_zero
  rw [jacobiTheta₂_eq_mul_tprod hτ z]
  have ha := tprod_fa_ne_zero hτ
  rw [mul_eq_zero, mul_eq_zero, or_iff_right ha, ← not_iff_not, not_or,
    tprod_ne_zero_iff (summable_norm_fb hτ z), tprod_ne_zero_iff (summable_norm_fc hτ z)]
  simp only [tripleB, tripleC, ne_eq, one_add_exp_eq_zero_iff, not_exists]
  constructor
  · rintro ⟨hb, hc⟩ m n rfl
    rcases lt_or_ge n 0 with hn | hn
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k + 1) := ⟨(-n - 1).toNat, by omega⟩
      refine hb k m ?_
      push_cast
      ring
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat, by omega⟩
      refine hc k (-m - 1) ?_
      push_cast
      ring
  · intro h
    refine ⟨fun n k hk => h k (-(n + 1)) ?_, fun n k hk => h (-k - 1) n ?_⟩
    · have : π * I * (2 * z - (1 + τ) - 2 * k + 2 * (n + 1) * τ) = 0 := by
        linear_combination hk
      have := (mul_eq_zero.mp this).resolve_left hπI
      push_cast
      linear_combination this / 2
    · have : π * I * (2 * z - (1 + τ) + 2 * k + 2 - 2 * n * τ) = 0 := by
        linear_combination -hk
      have := (mul_eq_zero.mp this).resolve_left hπI
      push_cast
      linear_combination this / 2

/-- The Jacobi theta function vanishes at `(1 + τ) / 2` when `0 < Im τ`. -/
theorem jacobiTheta₂_one_add_div_two {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₂ ((1 + τ) / 2) τ = 0 :=
  (jacobiTheta₂_eq_zero_iff hτ).mpr ⟨0, 0, by simp⟩

/-! ### The zeros are simple -/

namespace JacobiThetaZeros

/-- The product of the factors of the triple product other than the one vanishing at
`(1 + τ) / 2`. -/
private noncomputable def tripleRest (τ z : ℂ) : ℂ :=
  (∏' n, (1 + -tripleA τ n)) * (∏' n, (1 + tripleB τ z n)) * ∏' n, (1 + tripleC τ z (n + 1))

private theorem jacobiTheta₂_eq_mul_rest {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta₂ z τ = (1 + tripleC τ z 0) * tripleRest τ z := by
  have hs : Summable fun n => ‖tripleC τ z (n + 1)‖ :=
    (summable_nat_add_iff 1).mpr (summable_norm_fc hτ z)
  rw [jacobiTheta₂_eq_mul_tprod hτ z,
    tprod_eq_zero_mul' (f := fun n => 1 + tripleC τ z n) (multipliable_one_add_of_summable hs),
    tripleRest]
  ring

/-- A product `∏' n, (1 + f n z)` of entire functions with `‖f n z‖ ≤ C rⁿ` on a ball is
holomorphic on that ball. -/
private theorem differentiableOn_tprod {τ : ℂ} (hτ : 0 < τ.im) {f : ℕ → ℂ → ℂ} {z₀ : ℂ}
    {C : ℝ} (hf : ∀ n, Differentiable ℂ (f n))
    (hb : ∀ n, ∀ z ∈ Metric.ball z₀ 1, ‖f n z‖ ≤ C * qRatio τ ^ n) :
    DifferentiableOn ℂ (fun z => ∏' n, (1 + f n z)) (Metric.ball z₀ 1) := by
  have h := Summable.hasProdLocallyUniformlyOn_nat_one_add Metric.isOpen_ball
    (summable_const_mul_r_pow hτ C) (Eventually.of_forall hb)
    (fun n => (hf n).continuous.continuousOn)
  refine TendstoLocallyUniformlyOn.differentiableOn h (Eventually.of_forall fun s => ?_)
    Metric.isOpen_ball
  simpa [Finset.prod_fn] using
    DifferentiableOn.finsetProd (fun i _ => ((differentiable_const 1).add (hf i)).differentiableOn)

private theorem differentiableAt_rest {τ : ℂ} (hτ : 0 < τ.im) (z₀ : ℂ) :
    DifferentiableAt ℂ (tripleRest τ) z₀ := by
  have hbound : ∀ z ∈ Metric.ball z₀ 1, |z.im - z₀.im| ≤ 1 := fun z hz => by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    exact (abs_im_le_norm (z - z₀)).trans hz.le |>.trans_eq' (by simp)
  have hB : DifferentiableOn ℂ (fun z => ∏' n, (1 + tripleB τ z n)) (Metric.ball z₀ 1) := by
    refine differentiableOn_tprod hτ (C := Real.exp (-π * τ.im - 2 * π * (z₀.im - 1)))
      (fun n => by unfold tripleB; fun_prop) fun n z hz => ?_
    rw [norm_fb]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (pow_nonneg (r_nonneg τ) n)
    have h := (abs_le.mp (hbound z hz)).1
    nlinarith [mul_nonneg Real.pi_pos.le (by linarith : 0 ≤ z.im - z₀.im + 1)]
  have hC : DifferentiableOn ℂ (fun z => ∏' n, (1 + tripleC τ z (n + 1))) (Metric.ball z₀ 1) := by
    refine differentiableOn_tprod hτ
      (C := Real.exp (-π * τ.im + 2 * π * (z₀.im + 1)) * qRatio τ)
      (f := fun n z => tripleC τ z (n + 1))
      (fun n => by unfold tripleC; fun_prop) fun n z hz => ?_
    rw [norm_fc, pow_succ, mul_comm (qRatio τ ^ n) (qRatio τ), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
      (r_nonneg τ)) (pow_nonneg (r_nonneg τ) n)
    have h := (abs_le.mp (hbound z hz)).2
    nlinarith [mul_nonneg Real.pi_pos.le (by linarith : 0 ≤ z₀.im + 1 - z.im)]
  exact (((differentiableOn_const _).mul hB).mul hC).differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))

private theorem rest_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : tripleRest τ ((1 + τ) / 2) ≠ 0 := by
  have hpow := r_mul_r_pow_lt_one hτ
  refine mul_ne_zero (mul_ne_zero (tprod_fa_ne_zero hτ) ?_) ?_
  · refine (tprod_ne_zero_iff (summable_norm_fb hτ _)).mpr fun n =>
      one_add_ne_zero_of_norm_lt_one ?_
    rw [norm_fb, show -π * τ.im - 2 * π * ((1 + τ) / 2).im = -2 * π * τ.im by simp; ring, ← qRatio]
    exact hpow n
  · have hs : Summable fun n => ‖tripleC τ ((1 + τ) / 2) (n + 1)‖ :=
      (summable_nat_add_iff 1).mpr (summable_norm_fc hτ _)
    refine (tprod_ne_zero_iff hs).mpr fun n => one_add_ne_zero_of_norm_lt_one ?_
    rw [norm_fc, show -π * τ.im + 2 * π * ((1 + τ) / 2).im = 0 by simp; ring, Real.exp_zero,
      one_mul, pow_succ, mul_comm]
    exact hpow n

/-- At `(1 + τ) / 2` the `z`-derivative of the theta function is `2πi` times the product of the
nonvanishing factors. -/
private theorem jacobiTheta₂'_one_add_div_two {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₂' ((1 + τ) / 2) τ = 2 * π * I * tripleRest τ ((1 + τ) / 2) := by
  set z₀ := (1 + τ) / 2
  have hc0 : tripleC τ z₀ 0 = -1 := by
    rw [tripleC, show π * I * (2 * ((0 : ℕ) : ℂ) + 1) * τ - 2 * π * I * z₀ = -(π * I) by
      simp [z₀]; ring, exp_neg, exp_pi_mul_I]
    norm_num
  have hlin : HasDerivAt (fun z : ℂ => π * I * (2 * ((0 : ℕ) : ℂ) + 1) * τ - 2 * π * I * z)
      (-(2 * π * I)) z₀ := by
    simpa using ((hasDerivAt_id z₀).const_mul (2 * π * I)).const_sub
      (π * I * (2 * ((0 : ℕ) : ℂ) + 1) * τ)
  have hdc : HasDerivAt (fun z => 1 + tripleC τ z 0) (tripleC τ z₀ 0 * -(2 * π * I)) z₀ :=
    hlin.cexp.const_add 1
  have hprod := hdc.mul (differentiableAt_rest hτ z₀).hasDerivAt
  have heq : (jacobiTheta₂ · τ) = (fun z => 1 + tripleC τ z 0) * tripleRest τ :=
    funext fun z => jacobiTheta₂_eq_mul_rest hτ z
  have h2 : HasDerivAt (jacobiTheta₂ · τ)
      (tripleC τ z₀ 0 * -(2 * π * I) * tripleRest τ z₀ +
        (1 + tripleC τ z₀ 0) * deriv (tripleRest τ) z₀) z₀ := by
    rw [heq]; exact hprod
  rw [(hasDerivAt_jacobiTheta₂_fst z₀ hτ).unique h2, hc0]
  ring

end JacobiThetaZeros

/-- **The zeros of the Jacobi theta function are simple.** For `τ` with `0 < Im τ`, if
`jacobiTheta₂ z τ = 0` then the `z`-derivative `jacobiTheta₂' z τ` is nonzero. -/
theorem jacobiTheta₂'_ne_zero_of_jacobiTheta₂_eq_zero {τ : ℂ} (hτ : 0 < τ.im) {z : ℂ}
    (hz : jacobiTheta₂ z τ = 0) : jacobiTheta₂' z τ ≠ 0 := by
  obtain ⟨m, n, rfl⟩ := (jacobiTheta₂_eq_zero_iff hτ).mp hz
  set z₀ := (1 + τ) / 2
  have h0 : jacobiTheta₂' z₀ τ ≠ 0 := by
    rw [jacobiTheta₂'_one_add_div_two hτ]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) (rest_ne_zero hτ)
  -- Moving by `1` does not change `jacobiTheta₂'`.
  have hm : ∀ (w : ℂ) (m : ℤ), jacobiTheta₂' (w + m) τ = jacobiTheta₂' w τ := by
    intro w m
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih => rw [← ih]; push_cast; rw [← add_assoc, jacobiTheta₂'_add_left]
    | pred k ih =>
      rw [← ih]
      push_cast
      rw [show w + -k = w + (-k - 1) + 1 by ring, jacobiTheta₂'_add_left]
  -- Moving by `τ` multiplies `jacobiTheta₂'` by a nonzero factor at a zero.
  have hτstep : ∀ w : ℂ, jacobiTheta₂ w τ = 0 →
      (jacobiTheta₂' (w + τ) τ ≠ 0 ↔ jacobiTheta₂' w τ ≠ 0) := by
    intro w hw
    rw [jacobiTheta₂'_add_left', hw, mul_zero, sub_zero]
    exact ⟨fun h h' => h (by rw [h', mul_zero]), fun h => mul_ne_zero (exp_ne_zero _) h⟩
  have hzero : ∀ k : ℤ, jacobiTheta₂ (z₀ + k * τ) τ = 0 := fun k =>
    (jacobiTheta₂_eq_zero_iff hτ).mpr ⟨0, k, by simp [z₀]⟩
  have hn : ∀ k : ℤ, jacobiTheta₂' (z₀ + k * τ) τ ≠ 0 := by
    intro k
    induction k using Int.induction_on with
    | zero => simpa using h0
    | succ k ih =>
      have := (hτstep _ (hzero k)).mpr ih
      push_cast
      rwa [add_mul, one_mul, ← add_assoc]
    | pred k ih =>
      have hk := hzero (-k - 1)
      refine (hτstep _ hk).mp ?_
      push_cast at ih ⊢
      rwa [add_assoc, ← add_one_mul, show -(k : ℂ) - 1 + 1 = -k by ring]
  rw [add_right_comm, hm]
  exact hn n

/-- **The zeros of the Jacobi theta function have order one.** For `τ` with `0 < Im τ`, if
`jacobiTheta₂ z τ = 0` then the analytic order of `w ↦ jacobiTheta₂ w τ` at `z` is `1`. -/
theorem analyticOrderAt_jacobiTheta₂_eq_one {τ : ℂ} (hτ : 0 < τ.im) {z : ℂ}
    (hz : jacobiTheta₂ z τ = 0) : analyticOrderAt (jacobiTheta₂ · τ) z = 1 := by
  have hd : Differentiable ℂ (jacobiTheta₂ · τ) := fun w => differentiableAt_jacobiTheta₂_fst w hτ
  refine (hd.analyticAt z).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz ?_
  rw [(hasDerivAt_jacobiTheta₂_fst z hτ).deriv]
  exact jacobiTheta₂'_ne_zero_of_jacobiTheta₂_eq_zero hτ hz

/-! ### Balanced ratios of translated theta functions -/

/-- **Theta ratios are invariant under $z \mapsto z + 1$.** For `a b : Fin d → ℂ` and all $z, \tau$,
the value of `(∏ i, jacobiTheta₂ (z - a i) τ) / ∏ i, jacobiTheta₂ (z - b i) τ` is unchanged when $z$
is replaced by $z + 1$ (with Lean's convention $x / 0 = 0$, at every $z$). -/
theorem jacobiTheta₂_prod_div_prod_add_left {d : ℕ} (a b : Fin d → ℂ) (z τ : ℂ) :
    (∏ i, jacobiTheta₂ (z + 1 - a i) τ) / ∏ i, jacobiTheta₂ (z + 1 - b i) τ =
      (∏ i, jacobiTheta₂ (z - a i) τ) / ∏ i, jacobiTheta₂ (z - b i) τ := by
  simp only [show ∀ c : ℂ, z + 1 - c = z - c + 1 from fun c => by ring, jacobiTheta₂_add_left]

/-- **Balanced theta ratios are invariant under $z \mapsto z + \tau$.** For `a b : Fin d → ℂ` with
`∑ i, a i - ∑ i, b i` an integer and all $z, \tau$, the value of
`(∏ i, jacobiTheta₂ (z - a i) τ) / ∏ i, jacobiTheta₂ (z - b i) τ` is unchanged when $z$ is replaced
by $z + \tau$ (with Lean's convention $x / 0 = 0$, at every $z$). Together with
`jacobiTheta₂_prod_div_prod_add_left`, the ratio is invariant under translation by
$\mathbb Z + \mathbb Z\tau$. -/
theorem jacobiTheta₂_prod_div_prod_add_left' {d : ℕ} (a b : Fin d → ℂ) (z τ : ℂ)
    (h : ∃ n : ℤ, ∑ i, a i - ∑ i, b i = n) :
    (∏ i, jacobiTheta₂ (z + τ - a i) τ) / ∏ i, jacobiTheta₂ (z + τ - b i) τ =
      (∏ i, jacobiTheta₂ (z - a i) τ) / ∏ i, jacobiTheta₂ (z - b i) τ := by
  obtain ⟨n, hn⟩ := h
  set e : ℂ → ℂ := fun c => -π * I * (τ + 2 * (z - c))
  simp only [show ∀ c : ℂ, z + τ - c = z - c + τ from fun c => by ring, jacobiTheta₂_add_left',
    Finset.prod_mul_distrib, ← exp_sum]
  have hsum : ∑ i, e (a i) - ∑ i, e (b i) = n * (2 * π * I) := by
    rw [← Finset.sum_sub_distrib]
    simp only [e]
    rw [show (fun i => -π * I * (τ + 2 * (z - a i)) - -π * I * (τ + 2 * (z - b i))) =
      fun i => 2 * π * I * (a i - b i) from funext fun i => by ring, ← Finset.mul_sum,
      Finset.sum_sub_distrib, hn]
    ring
  have hexp : cexp (∑ i, e (a i)) = cexp (∑ i, e (b i)) := by
    rw [← sub_eq_zero, ← mul_right_inj' (exp_ne_zero (-∑ i, e (b i))), mul_zero, mul_sub,
      ← exp_add, ← exp_add, neg_add_cancel, exp_zero, neg_add_eq_sub, hsum,
      exp_int_mul_two_pi_mul_I, sub_self]
  simp only [e] at hexp
  rw [hexp, mul_div_mul_left _ _ (exp_ne_zero _)]
