/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ShapeConformationalRatio.PanelReal

/-! # Initial bounds for the recursion

Far to the left of the mode `gg` is increasing, so `Aw W ≤ gg W` and `Bw W ≤ gg W / λ`
there.
-/

@[expose] public section

open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ShapeConformationalRatio.Half

open Domains.Biology.ShapeConformationalRatio.GevCore Domains.Biology.ShapeConformationalRatio.Conv

theorem integral_pdf_eq_one : ∫ s, exponentialPDFReal lam0 s = 1 := by
  have h := integral_w_mul lam0 (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [h]
  have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := lam0) one_pos (by norm_num)
  simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one] at this
  rw [integral_const_mul, this]
  norm_num

theorem integral_pdf_mul_s : ∫ s, exponentialPDFReal lam0 s * s = 1 / lam0 := by
  have h := integral_w_mul lam0 (fun s => s)
  rw [h]
  have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := lam0) (by norm_num) (by norm_num)
  have e : ((2 : ℝ) - 1) = 1 := by norm_num
  simp only [e, Real.rpow_one, Real.Gamma_two, mul_one] at this
  have e2 : ∫ s in Set.Ioi (0 : ℝ), lam0 * Real.exp (-(lam0 * s)) * s =
      lam0 * ∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-(lam0 * s)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
    ring
  rw [e2, this, Real.rpow_two]
  field_simp


theorem integral_pdf_mul_sq : ∫ s, exponentialPDFReal lam0 s * s ^ 2 = 2 / lam0 ^ 2 := by
  have h := integral_w_mul lam0 (fun s => s ^ 2)
  rw [h]
  have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (r := lam0) (by norm_num) (by norm_num)
  have e : ((3 : ℝ) - 1) = 2 := by norm_num
  have e3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  simp only [e, e3] at this
  have e2 : ∫ s in Set.Ioi (0 : ℝ), lam0 * Real.exp (-(lam0 * s)) * s ^ 2 =
      lam0 * ∫ s in Set.Ioi (0 : ℝ), s ^ (2 : ℝ) * Real.exp (-(lam0 * s)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
    rw [show (s : ℝ) ^ (2 : ℝ) = s ^ 2 by norm_cast]
    ring
  rw [e2, this, show ((1 : ℝ) / lam0) ^ (3 : ℝ) = (1 / lam0) ^ 3 by norm_cast]
  field_simp

theorem pe_anti {a y0 y : ℝ} (ha : 0 < a) (hy0 : a ≤ y0) (hy : y0 ≤ y) :
    y ^ a * Real.exp (-y) ≤ y0 ^ a * Real.exp (-y0) := by
  have hy0p : 0 < y0 := lt_of_lt_of_le ha hy0
  have hyp : 0 < y := lt_of_lt_of_le hy0p hy
  rw [Real.rpow_def_of_pos hyp, Real.rpow_def_of_pos hy0p, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := Real.log_le_sub_one_of_pos (div_pos hyp hy0p)
  rw [Real.log_div hyp.ne' hy0p.ne'] at h1
  have h2 : a * (Real.log y - Real.log y0) ≤ a * (y / y0 - 1) :=
    mul_le_mul_of_nonneg_left h1 ha.le
  have h3 : a * (y / y0 - 1) ≤ y - y0 := by
    have : a * (y / y0 - 1) = a / y0 * (y - y0) := by field_simp
    rw [this]
    have h4 : a / y0 ≤ 1 := (div_le_one hy0p).2 hy0
    nlinarith [sub_nonneg.2 hy]
  nlinarith

theorem gg_eq_zero_of_nonpos {v : ℝ} (h : xi0 / sg0 * v + (1 - xi0 * mu0 / sg0) ≤ 0) :
    gg v = 0 := by
  unfold gg gev gc
  rw [ite_eq_right (not_lt.2 h)]; simp

theorem exists_y_uf {v : ℝ} (h : 0 < xi0 / sg0 * v + (1 - xi0 * mu0 / sg0)) :
    ∃ y, 0 < y ∧ uf y = v := by
  set t := xi0 / sg0 * v + (1 - xi0 * mu0 / sg0) with ht
  refine ⟨t ^ (-(1 / xi0)), Real.rpow_pos_of_pos h _, ?_⟩
  rw [uf_eq, tf]
  rw [← Real.rpow_mul h.le]
  have : -(1 / xi0) * -xi0 = 1 := by field_simp
  rw [this, Real.rpow_one, ht]
  field_simp
  ring

theorem gg_le_of_le {y0 : ℝ} (hy0 : 1 + xi0 ≤ y0) :
    ∀ v ≤ uf y0, gg v ≤ gg (uf y0) := by
  intro v hv
  have hy0p : 0 < y0 := lt_of_lt_of_le (by norm_num [xi0]) hy0
  by_cases ht : 0 < xi0 / sg0 * v + (1 - xi0 * mu0 / sg0)
  · obtain ⟨y, hy, rfl⟩ := exists_y_uf ht
    have hyy : y0 ≤ y := by
      by_contra hc
      have := uf_strictAnti hy (not_le.1 hc)
      linarith
    rw [gg_uf hy, gg_uf hy0p]
    have := pe_anti (a := 1 + xi0) (by norm_num [xi0]) hy0 hyy
    have hs : (0 : ℝ) < sg0 := by norm_num [sg0]
    exact div_le_div_of_nonneg_right this hs.le
  · rw [gg_eq_zero_of_nonpos (not_lt.1 ht)]
    exact gg_nonneg _

theorem Aw_le_of {W G : ℝ} (hG : ∀ v ≤ W, gg v ≤ G) : Aw W ≤ G := by
  unfold Aw cv0
  have h1 : Integrable (fun s => exponentialPDFReal lam0 s * gg (W - s)) :=
    integrable_cv0 (by norm_num) (measurable_of_hasDerivAt hasDerivAt_gg) (fun x => by
      rw [abs_of_nonneg (gg_nonneg x)]; exact (le_abs_self _).trans (abs_gg_le x)) W
  have h2 : Integrable (fun s => exponentialPDFReal lam0 s * G) :=
    (integrable_exponentialPDFReal (by norm_num)).mul_const G
  have := integral_mono h1 h2 (fun s => by
    simp only
    by_cases hs : 0 ≤ s
    · exact mul_le_mul_of_nonneg_left (hG _ (by linarith)) (exponentialPDFReal_nonneg' (by
        norm_num) s)
    · rw [exponentialPDFReal_eq, ite_eq_right hs]; simp)
  rw [integral_mul_const, integral_pdf_eq_one, one_mul] at this
  exact this

theorem Bw_le_of {W G : ℝ} (hG : ∀ v ≤ W, gg v ≤ G) : Bw W ≤ G / lam0 := by
  unfold Bw cv1
  have h1 : Integrable (fun s => exponentialPDFReal lam0 s * (s * gg (W - s))) :=
    integrable_cv1 (by norm_num) (measurable_of_hasDerivAt hasDerivAt_gg) (fun x => by
      rw [abs_of_nonneg (gg_nonneg x)]; exact (le_abs_self _).trans (abs_gg_le x)) W
  have h2 : Integrable (fun s => exponentialPDFReal lam0 s * s * G) := by
    have := (integrable_mul_exponentialPDFReal (r := lam0) (by norm_num)).mul_const G
    refine this.congr (Eventually.of_forall fun s => ?_)
    simp only; ring
  have := integral_mono h1 h2 (fun s => by
    simp only
    by_cases hs : 0 ≤ s
    · have := hG (W - s) (by linarith)
      have hp := exponentialPDFReal_nonneg' (r := lam0) (by norm_num) s
      calc exponentialPDFReal lam0 s * (s * gg (W - s)) ≤ exponentialPDFReal lam0 s * (s * G) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this hs) hp
        _ = _ := by ring
    · rw [exponentialPDFReal_eq, ite_eq_right hs]; simp)
  rw [integral_mul_const, integral_pdf_mul_s] at this
  calc _ ≤ _ := this
    _ = G / lam0 := by field_simp

end Domains.Biology.ShapeConformationalRatio.Half
