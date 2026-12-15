/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ShapeConformationalRatio.Tails
public import Domains.Biology.ShapeConformationalRatio.Init
public import Domains.Biology.ShapeConformationalRatio.Info

/-! # The left tail of the Fisher integrand -/

@[expose] public section

open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ShapeConformationalRatio.Half

open Domains.Biology.ShapeConformationalRatio.GevCore Domains.Biology.ShapeConformationalRatio.Conv

theorem Rg_eq_zero_of_gg_eq_zero {z : ℝ} (h : gg z = 0) : Rg xi0 sg0 mu0 z = 0 := by
  unfold Rg
  have : gev xi0 sg0 mu0 z = 0 := h
  rw [this, div_zero]

theorem exists_y_of_gg_ne_zero {v : ℝ} (h : gg v ≠ 0) : ∃ y, 0 < y ∧ uf y = v := by
  by_cases ht : 0 < xi0 / sg0 * v + (1 - xi0 * mu0 / sg0)
  · exact exists_y_uf ht
  · exact absurd (gg_eq_zero_of_nonpos (not_lt.1 ht)) h

theorem Rg_uf_le {y : ℝ} (hy : 1 ≤ y) :
    Rg xi0 sg0 mu0 (uf y) ≤ y ^ 6 * Real.exp (-y) / sg0 ^ 3 := by
  have hy0 : 0 < y := lt_of_lt_of_le one_pos hy
  have hs : (0 : ℝ) < sg0 := by norm_num [sg0]
  have ht := tf_pos hy0
  have hgg : gg (uf y) = y * Real.exp (-y) / (sg0 * tf y) := gg_uf_eq_t hy0
  have hgp : 0 < gg (uf y) := by rw [hgg]; positivity
  have hRg : Rg xi0 sg0 mu0 (uf y) = gg' (uf y) ^ 2 / gg (uf y) := rfl
  rw [hRg, gg'_uf hy0, hgg]
  have htf : tf y = y ^ (-xi0) := rfl
  have h1 : 1 / tf y ≤ y := by
    rw [htf, Real.rpow_neg hy0.le, one_div, inv_inv]
    calc y ^ xi0 ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy (by norm_num [xi0])
      _ = y := Real.rpow_one y
  have h2 : (y - 1 - xi0) ^ 2 ≤ y ^ 2 := by
    have : (0 : ℝ) < xi0 := by norm_num [xi0]
    have h3 : xi0 < 1 := by norm_num [xi0]
    nlinarith
  have e : (y * Real.exp (-y) / (sg0 * tf y) * (y - 1 - xi0) / (sg0 * tf y)) ^ 2 /
      (y * Real.exp (-y) / (sg0 * tf y)) =
      y * Real.exp (-y) * (y - 1 - xi0) ^ 2 / (sg0 ^ 3 * tf y ^ 3) := by
    field_simp
  rw [e]
  have hyt : 1 ≤ y * tf y := by
    have := mul_le_mul_of_nonneg_right h1 ht.le
    rwa [one_div, inv_mul_cancel₀ ht.ne'] at this
  have hE := Real.exp_pos (-y)
  have h3 : y * Real.exp (-y) * (y - 1 - xi0) ^ 2 ≤ y ^ 6 * Real.exp (-y) * tf y ^ 3 := by
    have h4 : 1 ≤ (y * tf y) ^ 3 := one_le_pow₀ hyt
    have h5 : y * Real.exp (-y) * (y - 1 - xi0) ^ 2 ≤ y * Real.exp (-y) * y ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    calc _ ≤ y * Real.exp (-y) * y ^ 2 := h5
      _ = y ^ 3 * Real.exp (-y) * 1 := by ring
      _ ≤ y ^ 3 * Real.exp (-y) * (y * tf y) ^ 3 :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hs3 : 0 < sg0 ^ 3 := by positivity
  calc _ ≤ y ^ 6 * Real.exp (-y) * tf y ^ 3 * sg0 ^ 3 := mul_le_mul_of_nonneg_right h3 hs3.le
    _ = _ := by ring

theorem gg_uf_le {y : ℝ} (hy : 1 ≤ y) : gg (uf y) ≤ y ^ 2 * Real.exp (-y) / sg0 := by
  have hy0 : 0 < y := lt_of_lt_of_le one_pos hy
  have hs : (0 : ℝ) < sg0 := by norm_num [sg0]
  rw [gg_uf hy0]
  refine div_le_div_of_nonneg_right ?_ hs.le
  have : y ^ (1 + xi0) ≤ y ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hy (by norm_num [xi0])
  rw [show (y : ℝ) ^ (2 : ℝ) = y ^ 2 by norm_cast] at this
  exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le

theorem pow_exp_anti {n : ℕ} {y0 y : ℝ} (hn : 0 < n) (hy0 : (n : ℝ) ≤ y0) (hy : y0 ≤ y) :
    y ^ n * Real.exp (-y) ≤ y0 ^ n * Real.exp (-y0) := by
  have := pe_anti (a := (n : ℝ)) (by exact_mod_cast hn) hy0 hy
  simpa [Real.rpow_natCast] using this



/- The left end of the support of `gg`, negated. -/
def eE : ℝ := sg0 / xi0 - mu0

theorem eE_pos : 0 < eE := by norm_num [eE, sg0, xi0, mu0]
theorem eE_le : eE ≤ 0.026 := by norm_num [eE, sg0, xi0, mu0]

theorem gg_eq_zero_of_le {z : ℝ} (h : z ≤ -eE) : gg z = 0 := by
  apply gg_eq_zero_of_nonpos
  have : xi0 / sg0 * z + (1 - xi0 * mu0 / sg0) = xi0 / sg0 * (z + eE) := by
    unfold eE; field_simp
  rw [this]
  have : (0 : ℝ) ≤ xi0 / sg0 := by norm_num [xi0, sg0]
  nlinarith [mul_nonneg this (sub_nonneg.2 h)]

theorem lt_of_gg_ne_zero {z : ℝ} (h : gg z ≠ 0) : -eE < z := by
  by_contra hc
  exact h (gg_eq_zero_of_le (not_lt.1 hc))

theorem uf_nonpos {Y : ℝ} (hY : 39 ≤ Y) : uf Y ≤ 0 := by
  have hY0 : 0 < Y := by linarith
  rw [uf_eq_tf]
  have h1 : (6 : ℝ) ≤ Y ^ xi0 := by
    have : Y ^ (1 / 2 : ℝ) ≤ Y ^ xi0 :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [xi0])
    refine le_trans ?_ this
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have h2 : tf Y ≤ 1 / 6 := by
    unfold tf
    rw [Real.rpow_neg hY0.le]
    rw [one_div]
    exact inv_anti₀ (by norm_num) h1
  have hK : (0 : ℝ) ≤ sg0 / xi0 := by norm_num [sg0, xi0]
  have : sg0 / xi0 * tf Y ≤ sg0 / xi0 * (1 / 6) := mul_le_mul_of_nonneg_left h2 hK
  have h3 : sg0 / xi0 * (1 / 6) - (sg0 / xi0 - mu0) ≤ 0 := by norm_num [sg0, xi0, mu0]
  linarith

/- The sup bound for `Rg` far to the left. -/
def SRc : ℝ := 39 ^ 6 * Real.exp (-39) / sg0 ^ 3
def Gmc : ℝ := 39 ^ 2 * Real.exp (-39) / sg0

theorem SRc_nonneg : 0 ≤ SRc := by unfold SRc; positivity
theorem Gmc_nonneg : 0 ≤ Gmc := by unfold Gmc; positivity

theorem Rg_le_SRc {Ys z : ℝ} (hY : 39 ≤ Ys) (hz : z ≤ uf Ys) : Rg xi0 sg0 mu0 z ≤ SRc := by
  by_cases hg : gg z = 0
  · rw [Rg_eq_zero_of_gg_eq_zero hg]; exact SRc_nonneg
  · obtain ⟨y, hy0, rfl⟩ := exists_y_of_gg_ne_zero hg
    have hyY : Ys ≤ y := by
      by_contra hc
      have := uf_strictAnti hy0 (not_le.1 hc)
      linarith
    refine (Rg_uf_le (by linarith)).trans ?_
    unfold SRc
    have := pow_exp_anti (n := 6) (y0 := 39) (y := y) (by norm_num) (by norm_num) (by linarith)
    have hs : (0 : ℝ) < sg0 ^ 3 := by norm_num [sg0]
    exact div_le_div_of_nonneg_right this hs.le

theorem gg_le_Gmc {Ys z : ℝ} (hY : 39 ≤ Ys) (hz : z ≤ uf Ys) : gg z ≤ Gmc := by
  have h1 := gg_le_of_le (y0 := Ys) (by norm_num [xi0]; linarith) z hz
  refine h1.trans ((gg_uf_le (by linarith)).trans ?_)
  unfold Gmc
  have := pow_exp_anti (n := 2) (y0 := 39) (y := Ys) (by norm_num) (by norm_num) hY
  have hs : (0 : ℝ) < sg0 := by norm_num [sg0]
  exact div_le_div_of_nonneg_right this hs.le


theorem F_eq (x : ℝ) : gh x ^ 2 / fh x =
    fam' lam0 xi0 sg0 mu0 (1 / 2) x ^ 2 / fam lam0 xi0 sg0 mu0 (1 / 2) x := by
  unfold gh fh
  rw [deriv_shapeDensity half_mem x, shapeDensity_eq_fam half_mem x]

theorem zf_eq (x s : ℝ) : (x - 1 / 2 * s) / (1 - 1 / 2) = 2 * x - s := by ring

theorem sc_zero_of_gg_zero {x s : ℝ} (h : gg (2 * x - s) = 0) :
    sc xi0 sg0 mu0 (1 / 2) x s = 0 := by
  have hHq : Hq xi0 sg0 mu0 (1 / 2) x s = 0 := by
    unfold Hq
    rw [zf_eq]
    have : gev xi0 sg0 mu0 (2 * x - s) = 0 := h
    rw [this]; simp
  unfold sc
  rw [Hq'_eq_zero_of_Hq_eq_zero (by norm_num [sg0]) (by norm_num) hHq, hHq]
  simp

theorem sc_left_le {Ys x s : ℝ} (hY : 39 ≤ Ys) (hs : 0 ≤ s) (hx : x ≤ uf Ys / 2) :
    sc xi0 sg0 mu0 (1 / 2) x s ≤
      if -eE / 2 ≤ x then (32 * eE ^ 2 * SRc + 16 * Gmc) + 32 * SRc * s ^ 2 else 0 := by
  have hSR := SRc_nonneg
  have hGm := Gmc_nonneg
  have hsc0 := sc_nonneg (ξ := xi0) (σ := sg0) (μ := mu0) (by norm_num [sg0]) (p := 1 / 2)
    (by norm_num) x s
  have hz : 2 * x - s ≤ uf Ys := by linarith
  by_cases hg : gg (2 * x - s) = 0
  · rw [sc_zero_of_gg_zero hg]
    split_ifs
    · positivity
    · exact le_rfl
  · have hlt := lt_of_gg_ne_zero hg
    have hxe : -eE / 2 ≤ x := by linarith
    rw [ite_eq_left hxe]
    have hle := sc_le (ξ := xi0) (σ := sg0) (μ := mu0) (by norm_num [sg0]) (p := 1 / 2) (by
        norm_num) x s
    rw [zf_eq] at hle
    have hR : Rg xi0 sg0 mu0 (2 * x - s) ≤ SRc := Rg_le_SRc hY hz
    have hG : gev xi0 sg0 mu0 (2 * x - s) ≤ Gmc := gg_le_Gmc hY hz
    have hR0 := Rg_nonneg (ξ := xi0) (σ := sg0) (μ := mu0) (by norm_num [sg0]) (2 * x - s)
    have hz2 : (2 * x - s) ^ 2 ≤ eE ^ 2 := by
      have h1 := uf_nonpos hY
      have h2 := eE_pos
      nlinarith
    refine hle.trans ?_
    have h8 : ((1 : ℝ) - 1 / 2) ^ 3 = 1 / 8 := by norm_num
    rw [h8]
    have : (4 * (2 * x - s) ^ 2 + 4 * s ^ 2) * Rg xi0 sg0 mu0 (2 * x - s) ≤
        (4 * eE ^ 2 + 4 * s ^ 2) * SRc := by
      have := mul_le_mul (by linarith : 4 * (2 * x - s) ^ 2 + 4 * s ^ 2 ≤ 4 * eE ^ 2 + 4 * s ^ 2)
        hR hR0 (by positivity)
      exact this
    rw [div_le_iff₀ (by norm_num)]
    have e1 : (4 * eE ^ 2 + 4 * s ^ 2) * SRc = 4 * (eE ^ 2 * SRc) + 4 * (SRc * s ^ 2) := by ring
    have e2 : (32 * eE ^ 2 * SRc + 16 * Gmc + 32 * SRc * s ^ 2) * (1 / 8) =
        4 * (eE ^ 2 * SRc) + 2 * Gmc + 4 * (SRc * s ^ 2) := by ring
    rw [e2]
    linarith


/- The integral of the Fisher integrand over a set, from a `lintegral` bound. -/
theorem setIntegral_F_le {T : Set ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∫⁻ x in T, ENNReal.ofReal (fam' lam0 xi0 sg0 mu0 (1 / 2) x ^ 2 /
      fam lam0 xi0 sg0 mu0 (1 / 2) x) ≤ ENNReal.ofReal C) :
    ∫ x in T, gh x ^ 2 / fh x ≤ C := by
  simp_rw [F_eq]
  have hnn : ∀ x, 0 ≤ fam' lam0 xi0 sg0 mu0 (1 / 2) x ^ 2 / fam lam0 xi0 sg0 mu0 (1 / 2) x :=
    fun x => div_nonneg (sq_nonneg _)
      (fam_nonneg (by norm_num [sg0]) (by norm_num [lam0]) (by norm_num) x)
  have hm : Measurable (fun x => fam' lam0 xi0 sg0 mu0 (1 / 2) x ^ 2 /
      fam lam0 xi0 sg0 mu0 (1 / 2) x) :=
    ((measurable_fam' (by norm_num [xi0]) _).pow_const 2).div (measurable_fam (by norm_num [xi0]) _)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hC h

/- Coefficients of the bound on the left tail. -/
def cL1 : ℝ := 32 * eE ^ 2 * SRc + 16 * Gmc
def cL2 : ℝ := 32 * SRc

theorem TL_lintegral {Ys : ℝ} (hY : 39 ≤ Ys) :
    ∫⁻ x in Set.Iic (uf Ys / 2), ENNReal.ofReal (fam' lam0 xi0 sg0 mu0 (1 / 2) x ^ 2 /
      fam lam0 xi0 sg0 mu0 (1 / 2) x) ≤
      ENNReal.ofReal ((uf Ys / 2 + eE / 2) * (cL1 + cL2 * (2 / lam0 ^ 2))) := by
  have hξ : (0 : ℝ) < xi0 := by norm_num [xi0]
  have hξ1 : xi0 ≤ 1 := by norm_num [xi0]
  have hσ : (0 : ℝ) < sg0 := by norm_num [sg0]
  have hlam : (0 : ℝ) < lam0 := by norm_num [lam0]
  have h1 := tail_lintegral_le' (lam := lam0) (μ := mu0) hξ hξ1 hσ hlam (p := 1 / 2)
    (by norm_num) (measurableSet_Iic (a := uf Ys / 2))
    (fun x s => if -eE / 2 ≤ x then cL1 + cL2 * s ^ 2 else 0)
    (fun s hs x hx => by
      have := sc_left_le hY hs hx
      simpa [cL1, cL2] using this)
  refine h1.trans ?_
  set X := uf Ys / 2 with hX
  have hlen : 0 ≤ X + eE / 2 := by
    have : -eE < uf Ys := by
      rw [uf_eq_tf]
      have := tf_pos (show 0 < Ys by linarith)
      have h0 : (0 : ℝ) < sg0 / xi0 := by norm_num [sg0, xi0]
      unfold eE; nlinarith [mul_pos h0 this]
    rw [hX]; linarith
  have hc1 : 0 ≤ cL1 := by
    unfold cL1
    have := eE_pos
    have := SRc_nonneg
    have := Gmc_nonneg
    positivity
  have hc2 : 0 ≤ cL2 := by unfold cL2; have := SRc_nonneg; positivity
  have hinner : ∀ s, ∫⁻ x in Set.Iic X, ENNReal.ofReal (exponentialPDFReal lam0 s *
      (if -eE / 2 ≤ x then cL1 + cL2 * s ^ 2 else 0)) =
      ENNReal.ofReal (exponentialPDFReal lam0 s * (cL1 + cL2 * s ^ 2)) *
        ENNReal.ofReal (X + eE / 2) := by
    intro s
    have e : (fun x => ENNReal.ofReal (exponentialPDFReal lam0 s *
        (if -eE / 2 ≤ x then cL1 + cL2 * s ^ 2 else 0))) =
        (Set.Ici (-eE / 2)).indicator (fun _ => ENNReal.ofReal (exponentialPDFReal lam0 s *
          (cL1 + cL2 * s ^ 2))) := by
      funext x
      by_cases hx : -eE / 2 ≤ x
      · simp [hx]
      · simp [hx]
    rw [e, lintegral_indicator_const measurableSet_Ici, Measure.restrict_apply measurableSet_Ici]
    congr 1
    rw [show Set.Ici (-eE / 2) ∩ Set.Iic X = Set.Icc (-eE / 2) X by
      ext x; simp [Set.mem_Icc], Real.volume_Icc]
    congr 1; ring
  simp_rw [hinner]
  rw [lintegral_mul_const _ (by
    have : Measurable (fun s => exponentialPDFReal lam0 s * (cL1 + cL2 * s ^ 2)) :=
      (measurable_exponentialPDFReal lam0).mul (by fun_prop)
    exact this.ennreal_ofReal)]
  have hint : Integrable (fun s => exponentialPDFReal lam0 s * (cL1 + cL2 * s ^ 2)) := by
    have a1 := (integrable_exponentialPDFReal hlam).const_mul cL1
    have a2 := (integrable_sq_mul_exponentialPDFReal hlam).const_mul cL2
    refine (a1.add a2).congr (Eventually.of_forall fun s => ?_)
    simp only [Pi.add_apply]; ring
  have hval : ∫ s, exponentialPDFReal lam0 s * (cL1 + cL2 * s ^ 2) = cL1 + cL2 * (2 / lam0 ^ 2) :=
      by
    have a1 := (integrable_exponentialPDFReal hlam).const_mul cL1
    have a2 := (integrable_sq_mul_exponentialPDFReal hlam).const_mul cL2
    have e : (fun s => exponentialPDFReal lam0 s * (cL1 + cL2 * s ^ 2)) =
        fun s => cL1 * exponentialPDFReal lam0 s + cL2 * (s ^ 2 * exponentialPDFReal lam0 s) := by
      funext s; ring
    rw [e, integral_add a1 a2, integral_const_mul, integral_const_mul, integral_pdf_eq_one]
    have : ∫ s, s ^ 2 * exponentialPDFReal lam0 s = 2 / lam0 ^ 2 := by
      rw [← integral_pdf_mul_sq]
      congr 1; funext s; ring
    rw [this]; ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun s => mul_nonneg (exponentialPDFReal_nonneg' hlam.le s)
      (by positivity)), hval, ← ENNReal.ofReal_mul (by
        have : 0 ≤ cL2 * (2 / lam0 ^ 2) := by positivity
        linarith)]
  refine le_of_eq ?_
  congr 1; ring


theorem exp_neg_39_le : Real.exp (-39) ≤ 2e-17 := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h2 : Real.exp 39 = Real.exp 1 ^ 39 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h3 : (2.7 : ℝ) ^ 39 ≤ Real.exp 1 ^ 39 := pow_le_pow_left₀ (by norm_num) h1.le 39
  have h4 : (5e16 : ℝ) ≤ Real.exp 39 := by rw [h2]; exact le_trans (by norm_num) h3
  rw [Real.exp_neg]
  have : (0 : ℝ) < Real.exp 39 := Real.exp_pos _
  rw [inv_le_comm₀ this (by norm_num)]
  refine le_trans ?_ h4
  norm_num

theorem TL_bound {Ys : ℝ} (hY : 39 ≤ Ys) : ∫ x in Set.Iic (uf Ys / 2), gh x ^ 2 / fh x ≤ 0.0003 :=
    by
  refine setIntegral_F_le (by norm_num) ((TL_lintegral hY).trans (ENNReal.ofReal_le_ofReal ?_))
  have hE := exp_neg_39_le
  have hE0 := Real.exp_pos (-39)
  have hSR : SRc ≤ 6e-4 := by
    unfold SRc
    rw [div_le_iff₀ (by norm_num [sg0])]
    norm_num [sg0]
    nlinarith
  have hGm : Gmc ≤ 1e-12 := by
    unfold Gmc
    rw [div_le_iff₀ (by norm_num [sg0])]
    norm_num [sg0]
    nlinarith
  have hS0 := SRc_nonneg
  have hG0 := Gmc_nonneg
  have heE := eE_le
  have heE0 := eE_pos
  have hu := uf_nonpos hY
  have hc1 : cL1 ≤ 2e-5 := by
    unfold cL1
    have : eE ^ 2 ≤ 0.026 ^ 2 := by nlinarith
    nlinarith
  have hc2 : cL2 ≤ 0.0192 := by unfold cL2; linarith
  have hc20 : 0 ≤ cL2 := by unfold cL2; positivity
  have hl : (2 : ℝ) / lam0 ^ 2 ≤ 0.93 := by norm_num [lam0]
  have hprod : cL2 * (2 / lam0 ^ 2) ≤ 0.0192 * 0.93 := by
    have : (0 : ℝ) ≤ 2 / lam0 ^ 2 := by positivity
    nlinarith
  have hsum : cL1 + cL2 * (2 / lam0 ^ 2) ≤ 0.0179 + 2e-5 := by linarith
  have hlen : uf Ys / 2 + eE / 2 ≤ 0.013 := by linarith
  have hlen0 : 0 ≤ uf Ys / 2 + eE / 2 := by
    have : -eE < uf Ys := by
      rw [uf_eq_tf]
      have := tf_pos (show 0 < Ys by linarith)
      have h0 : (0 : ℝ) < sg0 / xi0 := by norm_num [sg0, xi0]
      unfold eE; nlinarith [mul_pos h0 this]
    linarith
  have hpos : 0 ≤ cL1 + cL2 * (2 / lam0 ^ 2) := by
    have : 0 ≤ cL1 := by unfold cL1; positivity
    have : (0 : ℝ) ≤ 2 / lam0 ^ 2 := by positivity
    positivity
  calc (uf Ys / 2 + eE / 2) * (cL1 + cL2 * (2 / lam0 ^ 2)) ≤ 0.013 * (0.0179 + 2e-5) :=
        mul_le_mul hlen hsum hpos (by norm_num)
    _ ≤ 0.0003 := by norm_num

end Domains.Biology.ShapeConformationalRatio.Half
