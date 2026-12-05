/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.FrickeCuspForm
public import Mathlib.NumberTheory.ModularForms.LFunction

/-!
# Decay of weight-two cusp forms on `Γ₀(N)` along `w ↦ i e^{-w}/√N`

For `N ≥ 1` and `f ∈ S₂(Γ₀(N))`, the point `z(w) = i e^{-w}/√N` lies in the upper half-plane for
`|Im w| < π/2`. On the strip `|Im w| ≤ 1/2`, `f(z(w))` decays faster than any exponential in
`|Re w|`: for every `A` there is `C` with `‖f(z(w))‖ ≤ C e^{-A |Re w|}`.

As `Re w → -∞`, `Im z(w) → ∞` like `e^{-Re w}`, and `f` decays exponentially at the cusp `i∞`
(Mathlib's `CuspFormClass.exp_decay_atImInfty`, with the global bound
`CuspFormClass.exists_bound` on the rest of the region). As `Re w → +∞`, the Fricke matrix
`W_N` maps `z(-w)` to `z(w)`, so `f(z(w)) = -e^{2w} (f ∣[2] W_N)(z(-w))` by
`CuspForm.fricke_apply_two`, which reduces this side to the first one for `f ∣[2] W_N`.

* `CuspForm.exists_norm_comp_I_mul_exp_neg_le`.
-/

@[expose] public section

set_option autoImplicit false

open Complex Set Filter Asymptotics CongruenceSubgroup ModularForm
open UpperHalfPlane hiding I
open scoped Real MatrixGroups ModularForm

namespace CuspForm

variable (N : ℕ) [NeZero N]

-- Above any height `y₀ > 0`, `‖h z‖ ≤ K e^{-2π Im z}`.
private lemma exists_norm_le_exp_of_le_im (h : CuspForm (Gamma0 N) 2) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℍ, y₀ ≤ z.im → ‖h z‖ ≤ K * Real.exp (-2 * π * z.im) := by
  have hmem : (1 : ℝ) ∈
      ((Gamma0 N : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [strictPeriods_Gamma0]
    exact AddSubgroup.mem_zmultiples 1
  obtain ⟨c, hc⟩ := isBigO_iff.mp (CuspFormClass.exp_decay_atImInfty h one_pos hmem)
  obtain ⟨Y, hY⟩ := (atImInfty_mem _).mp hc
  obtain ⟨C, hC⟩ := CuspFormClass.exists_bound h
  refine ⟨|c| + |C| / y₀ * Real.exp (2 * π * |Y|), by positivity, fun z hz ↦ ?_⟩
  have hzpos : 0 < z.im := hy₀.trans_le hz
  have hexp : 0 < Real.exp (-2 * π * z.im) := Real.exp_pos _
  rcases le_or_gt Y z.im with hYz | hYz
  · have h1 := hY z hYz
    simp only [Set.mem_ofPred_eq, div_one, Real.norm_eq_abs, abs_of_pos hexp] at h1
    calc ‖h z‖ ≤ c * Real.exp (-2 * π * z.im) := h1
      _ ≤ |c| * Real.exp (-2 * π * z.im) := by gcongr; exact le_abs_self c
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · have h1 := hC z
    have hk : ((2 : ℤ) : ℝ) / 2 = 1 := by norm_num
    rw [hk, Real.rpow_one] at h1
    have h2 : ‖h z‖ ≤ |C| / y₀ := by
      calc ‖h z‖ ≤ C / z.im := h1
        _ ≤ |C| / z.im := by gcongr; exact le_abs_self C
        _ ≤ |C| / y₀ := by gcongr
    have h3 : 1 ≤ Real.exp (2 * π * |Y|) * Real.exp (-2 * π * z.im) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have : z.im ≤ |Y| := hYz.le.trans (le_abs_self Y)
      nlinarith [Real.pi_pos]
    calc ‖h z‖ ≤ |C| / y₀ := h2
      _ ≤ |C| / y₀ * (Real.exp (2 * π * |Y|) * Real.exp (-2 * π * z.im)) :=
        le_mul_of_one_le_right (by positivity) h3
      _ = |C| / y₀ * Real.exp (2 * π * |Y|) * Real.exp (-2 * π * z.im) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (abs_nonneg c)

-- The imaginary part of `i a e^{-w}` is `a e^{-Re w} cos (Im w)`.
private lemma im_I_mul_exp_neg (a : ℝ) (w : ℂ) :
    (I * (a : ℂ) * cexp (-w)).im = a * Real.exp (-w.re) * Real.cos w.im := by
  simp [Complex.mul_im, Complex.exp_re, Complex.exp_im, Real.cos_neg]
  ring

-- On `|Im w| ≤ 1/2`, `cos (Im w) ≥ cos (1/2) > 0`.
private lemma cos_half_le_cos {w : ℂ} (hw : |w.im| ≤ 1 / 2) :
    Real.cos (1 / 2) ≤ Real.cos w.im := by
  rw [← Real.cos_abs w.im]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.two_le_pi]) hw

private lemma cos_half_pos : 0 < Real.cos (1 / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩

-- On `|Im w| ≤ 1/2` and `Re w ≤ 0`, `‖h(i a e^{-w})‖ ≤ C e^{-A |Re w|}`.
private lemma exists_norm_le_of_re_nonpos (h : CuspForm (Gamma0 N) 2) {a : ℝ} (ha : 0 < a)
    (A : ℝ) : ∃ C : ℝ, ∀ w : ℂ, |w.im| ≤ 1 / 2 → w.re ≤ 0 →
      ‖h (ofComplex (I * (a : ℂ) * cexp (-w)))‖ ≤ C * Real.exp (-A * |w.re|) := by
  set c : ℝ := a * Real.cos (1 / 2) with hc_def
  have hc : 0 < c := mul_pos ha cos_half_pos
  obtain ⟨K, hK0, hK⟩ := exists_norm_le_exp_of_le_im N h hc
  set m : ℕ := ⌈A⌉₊ with hm_def
  have hm : A ≤ m := Nat.le_ceil A
  refine ⟨K * m.factorial / (2 * π * c) ^ m, fun w hw hre ↦ ?_⟩
  have habs : |w.re| = -w.re := abs_of_nonpos hre
  -- the height of `i a e^{-w}`
  have hy : c * Real.exp |w.re| ≤ (I * (a : ℂ) * cexp (-w)).im := by
    rw [im_I_mul_exp_neg, habs, hc_def]
    have := cos_half_le_cos hw
    have h1 : 0 < Real.exp (-w.re) := Real.exp_pos _
    nlinarith [mul_le_mul_of_nonneg_left this (mul_pos ha h1).le]
  have hpos : 0 < (I * (a : ℂ) * cexp (-w)).im :=
    lt_of_lt_of_le (mul_pos hc (Real.exp_pos _)) hy
  set y := (I * (a : ℂ) * cexp (-w)).im with hy_def
  rw [ofComplex_apply_of_im_pos hpos]
  have hcy : c ≤ y := le_trans (le_mul_of_one_le_right hc.le (Real.one_le_exp (abs_nonneg _))) hy
  have h1 := hK ⟨_, hpos⟩ hcy
  simp only [UpperHalfPlane.im] at h1
  -- `e^{-2πy} ≤ m! (2πy)^{-m} ≤ m! (2πc)^{-m} e^{-m |Re w|}`
  have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have h2πc : 0 < 2 * π * c := by positivity
  have hexp1 : Real.exp (-2 * π * y) ≤ m.factorial / (2 * π * y) ^ m := by
    have := Real.pow_div_factorial_le_exp (2 * π * y) (by positivity) m
    rw [show -2 * π * y = -(2 * π * y) by ring, Real.exp_neg]
    rw [div_le_iff₀ hfac] at this
    rw [inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    linarith
  have hexp2 : (2 * π * c) ^ m * Real.exp (m * |w.re|) ≤ (2 * π * y) ^ m := by
    rw [show Real.exp (m * |w.re|) = Real.exp |w.re| ^ m by
      rw [← Real.exp_nat_mul]]
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    calc 2 * π * c * Real.exp |w.re| = 2 * π * (c * Real.exp |w.re|) := by ring
      _ ≤ 2 * π * y := by gcongr
  have hexp3 : Real.exp (-(m * |w.re|)) ≤ Real.exp (-A * |w.re|) := by
    apply Real.exp_le_exp.mpr
    nlinarith [abs_nonneg w.re]
  calc ‖h ⟨_, hpos⟩‖ ≤ K * Real.exp (-2 * π * y) := h1
    _ ≤ K * (m.factorial / (2 * π * y) ^ m) := by gcongr
    _ ≤ K * (m.factorial / ((2 * π * c) ^ m * Real.exp (m * |w.re|))) := by
        gcongr
    _ = K * m.factorial / (2 * π * c) ^ m * Real.exp (-(m * |w.re|)) := by
        rw [Real.exp_neg]
        field_simp
    _ ≤ K * m.factorial / (2 * π * c) ^ m * Real.exp (-A * |w.re|) := by
        gcongr

-- `W_N` maps `i e^{w}/√N` to `i e^{-w}/√N`, so `f(i e^{-w}/√N) = -e^{2w} (f ∣[2] W_N)(i e^{w}/√N)`.
private lemma comp_I_mul_exp_neg_eq (f : CuspForm (Gamma0 N) 2) {w : ℂ} (hw : |w.im| ≤ 1 / 2) :
    f (ofComplex (I * (((√(N : ℝ))⁻¹ : ℝ) : ℂ) * cexp (-w))) =
      -cexp (2 * w) * fricke N 2 f (ofComplex (I * (((√(N : ℝ))⁻¹ : ℝ) : ℂ) * cexp w)) := by
  set a : ℝ := (√(N : ℝ))⁻¹ with ha_def
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have ha : 0 < a := by positivity
  have hNa : (N : ℝ) * a ^ 2 = 1 := by
    rw [ha_def, inv_pow, Real.sq_sqrt hNpos.le, mul_inv_cancel₀ hNpos.ne']
  have hcos : 0 < Real.cos w.im := cos_half_pos.trans_le (cos_half_le_cos hw)
  have him₁ : 0 < (I * (a : ℂ) * cexp (-w)).im := by
    rw [im_I_mul_exp_neg]; exact mul_pos (mul_pos ha (Real.exp_pos _)) hcos
  have him₂ : 0 < (I * (a : ℂ) * cexp w).im := by
    have := im_I_mul_exp_neg a (-w)
    rw [neg_neg] at this
    rw [this]
    simpa using mul_pos (mul_pos ha (Real.exp_pos _)) hcos
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hNa' : (N : ℂ) * (a : ℂ) ^ 2 = 1 := by exact_mod_cast hNa
  have he : cexp w * cexp (-w) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have he0 : cexp w ≠ 0 := Complex.exp_ne_zero w
  rw [ofComplex_apply_of_im_pos him₁, ofComplex_apply_of_im_pos him₂, fricke_apply_two]
  have hW : frickeGL N • (⟨I * (a : ℂ) * cexp w, him₂⟩ : ℍ) = ⟨I * (a : ℂ) * cexp (-w), him₁⟩ := by
    ext
    rw [coe_frickeGL_smul, coe_mk, coe_mk]
    rw [div_eq_iff (by simp [hN, ha0, I_ne_zero, he0])]
    linear_combination (-(N : ℂ) * a ^ 2 * (cexp w * cexp (-w))) * I_sq +
      (N : ℂ) * a ^ 2 * he + hNa'
  rw [hW, coe_mk]
  set c := f ⟨I * (a : ℂ) * cexp (-w), him₁⟩ with hc
  rw [show cexp (2 * w) = cexp w * cexp w by rw [← Complex.exp_add, two_mul], zpow_neg,
    zpow_two]
  field_simp
  linear_combination (c * N * a ^ 2) * I_sq - c * hNa'

/-- **Decay along the strip.** For `f ∈ S₂(Γ₀(N))` and every `A`, there is `C` with
`‖f(i e^{-w}/√N)‖ ≤ C e^{-A |Re w|}` for all `w` with `|Im w| ≤ 1/2`. -/
theorem exists_norm_comp_I_mul_exp_neg_le (f : CuspForm (Gamma0 N) 2) (A : ℝ) :
    ∃ C : ℝ, ∀ w : ℂ, |w.im| ≤ 1 / 2 →
      ‖f (ofComplex (I * (((√(N : ℝ))⁻¹ : ℝ) : ℂ) * cexp (-w)))‖ ≤ C * Real.exp (-A * |w.re|) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have ha : 0 < (√(N : ℝ))⁻¹ := by positivity
  obtain ⟨C₁, hC₁⟩ := exists_norm_le_of_re_nonpos N f ha A
  obtain ⟨C₂, hC₂⟩ := exists_norm_le_of_re_nonpos N (fricke N 2 f) ha (A + 2)
  refine ⟨max C₁ C₂, fun w hw ↦ ?_⟩
  have hexp : 0 ≤ Real.exp (-A * |w.re|) := (Real.exp_pos _).le
  rcases le_or_gt w.re 0 with hre | hre
  · exact (hC₁ w hw hre).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hexp)
  · have hw' : |(-w).im| ≤ 1 / 2 := by simpa using hw
    have h2 := hC₂ (-w) hw' (by simp; linarith)
    rw [neg_neg] at h2
    rw [comp_I_mul_exp_neg_eq N f hw, norm_mul, norm_neg, Complex.norm_exp]
    have hre' : |(-w).re| = w.re := by simp [abs_of_pos hre]
    rw [hre'] at h2
    calc Real.exp (2 * w).re *
          ‖fricke N 2 f (ofComplex (I * (((√(N : ℝ))⁻¹ : ℝ) : ℂ) * cexp w))‖
        ≤ Real.exp (2 * w).re * (C₂ * Real.exp (-(A + 2) * w.re)) := by gcongr
      _ = C₂ * Real.exp (-A * |w.re|) := by
          rw [abs_of_pos hre, mul_left_comm, ← Real.exp_add]
          congr 2
          simp
          ring
      _ ≤ max C₁ C₂ * Real.exp (-A * |w.re|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hexp

end CuspForm
