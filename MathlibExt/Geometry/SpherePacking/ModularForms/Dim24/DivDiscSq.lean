/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`SpherePacking/MagicFunction/a/Schwartz/Basic.lean`
(Sphere-Packing-Lean, https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean, at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef):
Copyright (c) 2025 Sidharth Hariharan. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Sidharth Hariharan

Changes made: ported to Lean 4.36 and Mathlib v4.36.0, moved into the `MathlibExt` namespace,
and adapted the statements and proofs to this file and to the current Mathlib API.
-/

module

public import MathlibExt.NumberTheory.ModularForms.Discriminant.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
import MathlibExt.NumberTheory.ModularForms.QSeries.Multipliable

/-!
# Dividing by `Δ²` near the cusp

The kernels of the 24-dimensional magic function have `Δ²` in the denominator. By the product
formula `Δ(z) = q ∏_{n ≥ 1} (1 - qⁿ)²⁴` with `q = e^{2πiz}`, the quotient `Δ(z)/q` is bounded
below by the positive constant `∏_{n ≥ 1} (1 - e^{-πn})²⁴` on the region `Im z > 1/2`. Hence a
function bounded by `C e^{-2πn Im z}` there stays bounded by `C' e^{-2π(n - 2) Im z}` after
division by `Δ²`; this replaces the bound of the 8-dimensional proof for division by `Δ`.

## Main statements

* `norm_cexp_two_pi_I_mul`: `‖e^{2πiz}‖ = e^{-2π Im z}`.
* `exists_lower_bound_norm_Δ_div_cexp`: `c ≤ ‖Δ(z)/e^{2πiz}‖` on `Im z > 1/2`, with `c > 0`.
* `norm_div_Δ_sq_le`: division of a bound `C e^{-2πn Im z}` by `Δ²` on `Im z > 1/2`.
-/

namespace MathlibExt.Geometry.SpherePacking.Dim24

open MathlibExt.Discriminant MathlibExt.QSeries
open UpperHalfPlane hiding I
open Complex Real

noncomputable section

/-- For $z \in \mathbb{H}$, the nome $q = e^{2\pi i z}$ has norm
$\lvert e^{2\pi i z}\rvert = e^{-2\pi \operatorname{Im} z}$. -/
public lemma norm_cexp_two_pi_I_mul (z : ℍ) :
    ‖cexp (2 * π * I * z)‖ = rexp (-2 * π * z.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

/-- Monotonicity of `∏'` for nonnegative multipliable real families. -/
private lemma tprod_le_tprod_of_nonneg {β : Type*} {f g : β → ℝ} (hfnn : 0 ≤ f) (hfg : f ≤ g)
    (hf : Multipliable f) (hg : Multipliable g) : ∏' b, f b ≤ ∏' b, g b :=
  le_of_tendsto_of_tendsto' hf.hasProd hg.hasProd fun _ ↦
    Finset.prod_le_prod₀ (fun i _ ↦ hfnn i) fun i _ ↦ hfg i

private lemma summable_rexp_neg_mul_pnat {r : ℝ} (hr : 0 < r) :
    Summable fun n : ℕ+ ↦ rexp (-r * n) := by
  have h : Summable fun n : ℕ ↦ rexp (n * -r) := Real.summable_exp_nat_mul_iff.2 (by linarith)
  exact (h.comp_injective PNat.coe_injective).congr fun n ↦ by simp [mul_comm]

private lemma one_sub_rexp_pos {r : ℝ} (hr : 0 < r) (n : ℕ+) : 0 < 1 - rexp (-r * n) := by
  have : 0 < r * (n : ℝ) := mul_pos hr (by exact_mod_cast n.pos)
  rw [sub_pos, Real.exp_lt_one_iff]
  linarith

private lemma summable_log_one_sub_rexp_pow {r : ℝ} (hr : 0 < r) :
    Summable fun n : ℕ+ ↦ Real.log ((1 - rexp (-r * n)) ^ 24) := by
  have h := (Real.summable_log_one_add_of_summable (summable_rexp_neg_mul_pnat hr).neg).mul_left
    (24 : ℝ)
  refine h.congr fun n ↦ ?_
  rw [Real.log_pow, sub_eq_add_neg]
  norm_num

private lemma multipliable_one_sub_rexp_pow {r : ℝ} (hr : 0 < r) :
    Multipliable fun n : ℕ+ ↦ (1 - rexp (-r * n)) ^ 24 :=
  Real.multipliable_of_summable_log (fun n ↦ pow_pos (one_sub_rexp_pos hr n) _)
    (summable_log_one_sub_rexp_pow hr)

private lemma tprod_one_sub_rexp_pow_pos {r : ℝ} (hr : 0 < r) :
    0 < ∏' n : ℕ+, (1 - rexp (-r * n)) ^ 24 := by
  rw [← Real.rexp_tsum_eq_tprod (fun n ↦ pow_pos (one_sub_rexp_pos hr n) _)
    (summable_log_one_sub_rexp_pow hr)]
  exact Real.exp_pos _

/-- The modular discriminant $\Delta$ divided by $e^{2\pi i z}$ is bounded away from $0$ on the
region $\operatorname{Im} z > 1/2$: there is a real $c > 0$ with
$c \le \lvert \Delta(z) / e^{2\pi i z}\rvert$ for every $z \in \mathbb{H}$ with
$\operatorname{Im} z > 1/2$. -/
public theorem exists_lower_bound_norm_Δ_div_cexp :
    ∃ c > 0, ∀ z : ℍ, 1 / 2 < z.im → c ≤ ‖Δ z / cexp (2 * π * I * z)‖ := by
  refine ⟨∏' n : ℕ+, (1 - rexp (-π * n)) ^ 24, tprod_one_sub_rexp_pow_pos Real.pi_pos,
    fun z hz ↦ ?_⟩
  have hq : cexp (2 * π * I * z) ≠ 0 := Complex.exp_ne_zero _
  rw [Δ_eq_qProd_pnat, mul_div_cancel_left₀ _ hq]
  have hmul := multipliable_one_sub_cexp_pow_pnat z
  rw [show ‖∏' n : ℕ+, (1 - cexp (2 * π * I * n * z)) ^ 24‖ =
      ∏' n : ℕ+, ‖(1 - cexp (2 * π * I * n * z)) ^ 24‖ from
    hmul.map_tprod (normHom : ℂ →*₀ ℝ) continuous_norm]
  refine tprod_le_tprod_of_nonneg (fun n ↦ (pow_pos (one_sub_rexp_pos Real.pi_pos n) _).le)
    (fun n ↦ ?_) (multipliable_one_sub_rexp_pow Real.pi_pos)
    (hmul.map (normHom : ℂ →*₀ ℝ) continuous_norm)
  have hn : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hnorm : ‖cexp (2 * π * I * n * z)‖ = rexp (-2 * π * n * z.im) := by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
  have hle : rexp (-2 * π * n * z.im) ≤ rexp (-π * n) := by
    rw [Real.exp_le_exp]
    have : 0 ≤ π * n * (2 * z.im - 1) := mul_nonneg (mul_pos Real.pi_pos hn).le (by linarith)
    linarith
  rw [norm_pow]
  refine pow_le_pow_left₀ (one_sub_rexp_pos Real.pi_pos n).le ?_ 24
  calc 1 - rexp (-π * n) ≤ 1 - ‖cexp (2 * π * I * n * z)‖ := by rw [hnorm]; linarith
    _ = ‖(1 : ℂ)‖ - ‖cexp (2 * π * I * n * z)‖ := by simp
    _ ≤ ‖1 - cexp (2 * π * I * n * z)‖ := norm_sub_norm_le _ _

/-- On `Im z > 1/2`, `‖Δ z‖ ≥ c e^{-2π Im z}` for a constant `c > 0`. -/
private theorem exists_lower_bound_norm_Δ :
    ∃ c > 0, ∀ z : ℍ, 1 / 2 < z.im → c * rexp (-2 * π * z.im) ≤ ‖Δ z‖ := by
  obtain ⟨c, hc, h⟩ := exists_lower_bound_norm_Δ_div_cexp
  refine ⟨c, hc, fun z hz ↦ ?_⟩
  have hq : ‖cexp (2 * π * I * z)‖ = rexp (-2 * π * z.im) := norm_cexp_two_pi_I_mul z
  have hq0 : 0 < ‖cexp (2 * π * I * z)‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have h1 := h z hz
  rw [norm_div, le_div_iff₀ hq0, hq] at h1
  exact h1

/-- Division by $\Delta^2$ near the cusp [CKMRV, proof of Lemma 2.1]: let
$f : \mathbb{H} \to \mathbb{C}$ and real $C$, $n$ satisfy
$\lvert f(z)\rvert \le C e^{-2\pi n \operatorname{Im} z}$ for every
$z \in \mathbb{H}$ with $\operatorname{Im} z > 1/2$. Then there is a real $C'$ with
$\lvert f(z) / \Delta(z)^2\rvert \le C' e^{-2\pi (n - 2) \operatorname{Im} z}$ for every such $z$,
where $\Delta$ is the modular discriminant. -/
public theorem norm_div_Δ_sq_le {f : ℍ → ℂ} {C n : ℝ}
    (hf : ∀ z : ℍ, 1 / 2 < z.im → ‖f z‖ ≤ C * rexp (-2 * π * n * z.im)) :
    ∃ C', ∀ z : ℍ, 1 / 2 < z.im → ‖f z / Δ z ^ 2‖ ≤ C' * rexp (-2 * π * (n - 2) * z.im) := by
  obtain ⟨c, hc, h⟩ := exists_lower_bound_norm_Δ
  refine ⟨|C| / c ^ 2, fun z hz ↦ ?_⟩
  have hE : 0 < rexp (-2 * π * z.im) := Real.exp_pos _
  have hΔ : c * rexp (-2 * π * z.im) ≤ ‖Δ z‖ := h z hz
  have hcE : 0 < c * rexp (-2 * π * z.im) := mul_pos hc hE
  have hsq : (c * rexp (-2 * π * z.im)) ^ 2 ≤ ‖Δ z ^ 2‖ := by
    rw [norm_pow]; exact pow_le_pow_left₀ hcE.le hΔ 2
  have hsplit : rexp (-2 * π * n * z.im) =
      rexp (-2 * π * (n - 2) * z.im) * rexp (-2 * π * z.im) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [norm_div, div_le_iff₀ ((pow_pos hcE 2).trans_le hsq)]
  calc ‖f z‖ ≤ C * rexp (-2 * π * n * z.im) := hf z hz
    _ ≤ |C| * rexp (-2 * π * n * z.im) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
    _ = |C| / c ^ 2 * rexp (-2 * π * (n - 2) * z.im) * (c * rexp (-2 * π * z.im)) ^ 2 := by
        rw [hsplit]; field_simp
    _ ≤ |C| / c ^ 2 * rexp (-2 * π * (n - 2) * z.im) * ‖Δ z ^ 2‖ :=
        mul_le_mul_of_nonneg_left hsq (by positivity)

end

end MathlibExt.Geometry.SpherePacking.Dim24
