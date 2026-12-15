/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ShapeConformationalRatio.TailR

/-! # Explicit bounds for the integrals of `Rg` and `z² Rg` -/

@[expose] public section

open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ShapeConformationalRatio.Half

open Domains.Biology.ShapeConformationalRatio.GevCore Domains.Biology.ShapeConformationalRatio.Conv

/- Constants from `R0_le` and `R0_tail`. -/
def Bc0 : ℝ := 2 * (1 / xi0) ^ 2 * 721 + 2 * (1 + 1 / xi0) ^ 2 * 721
def Kc0 : ℝ := (1 + 2 * (1 / xi0)) ^ 2

theorem R0_le' (t : ℝ) : R0 xi0 t ≤ Bc0 :=
  R0_le (by norm_num [xi0]) (by norm_num [xi0]) t

theorem R0_tail' {t : ℝ} (ht : 1 ≤ t) : R0 xi0 t ≤ Kc0 * t ^ (-(1 / xi0) - 3) :=
  R0_tail (by norm_num [xi0]) ht

theorem Bc0_nonneg : 0 ≤ Bc0 := by unfold Bc0; positivity

/- A bound for `∫ t^k R0` on `(-∞, 1]`. -/
theorem setIntegral_Iic_le {f : ℝ → ℝ} (hf : Integrable f) (hf0 : ∀ t ≤ 0, f t = 0)
    (hfB : ∀ t, t ≤ 1 → f t ≤ Bc0) (_hnn : ∀ t, 0 ≤ f t) : ∫ t in Set.Iic (1 : ℝ), f t ≤ Bc0 := by
  have hind : Integrable ((Set.Ioc (0 : ℝ) 1).indicator (fun _ => Bc0)) :=
    (integrable_indicator_iff measurableSet_Ioc).2 (by simp)
  have h := setIntegral_mono_on (s := Set.Iic (1 : ℝ)) hf.integrableOn hind.integrableOn
    measurableSet_Iic (fun t ht => by
      by_cases h0 : t ≤ 0
      · rw [hf0 t h0, Set.indicator_of_notMem (by simp [h0])]
      · rw [Set.indicator_of_mem (show t ∈ Set.Ioc (0 : ℝ) 1 from ⟨not_le.1 h0, ht⟩)]
        exact hfB t ht)
  refine h.trans (le_of_eq ?_)
  rw [setIntegral_indicator measurableSet_Ioc, setIntegral_const]
  rw [show Set.Iic (1 : ℝ) ∩ Set.Ioc 0 1 = Set.Ioc 0 1 by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]; constructor
    · exact fun h => h.2
    · exact fun h => ⟨h.2, h⟩]
  simp


theorem integral_le_of_tail {f : ℝ → ℝ} (hf : Integrable f) (hf0 : ∀ t ≤ 0, f t = 0)
    (hfB : ∀ t, t ≤ 1 → f t ≤ Bc0) (hnn : ∀ t, 0 ≤ f t) {e : ℝ} (he : e < -1)
    (hfK : ∀ t, 1 ≤ t → f t ≤ Kc0 * t ^ e) : ∫ t, f t ≤ Bc0 + Kc0 * (-1 / (e + 1)) := by
  rw [← integral_add_compl (measurableSet_Iic (a := (1 : ℝ))) hf, Set.compl_Iic]
  refine add_le_add (setIntegral_Iic_le hf hf0 hfB hnn) ?_
  have hint : IntegrableOn (fun t : ℝ => Kc0 * t ^ e) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt he one_pos).const_mul Kc0
  have h := setIntegral_mono_on hf.integrableOn hint measurableSet_Ioi
    (fun t ht => hfK t (le_of_lt ht))
  refine h.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_Ioi_rpow_of_lt he one_pos, Real.one_rpow]

theorem integral_R0_le : ∫ t, R0 xi0 t ≤ Bc0 + Kc0 * (-1 / ((-(1 / xi0) - 3) + 1)) :=
  integral_le_of_tail (integrable_R0 (by norm_num [xi0]) (by norm_num [xi0]))
    (fun t ht => R0_of_nonpos _ ht) (fun t _ => R0_le' t) (fun t => R0_nonneg _ t)
    (by norm_num [xi0]) (fun t ht => R0_tail' ht)

theorem integral_sq_R0_le :
    ∫ t, t ^ 2 * R0 xi0 t ≤ Bc0 + Kc0 * (-1 / ((-(1 / xi0) - 1) + 1)) := by
  refine integral_le_of_tail
    (integrable_sq_mul_R0 (by norm_num [xi0]) (by norm_num [xi0]))
    (fun t ht => by rw [R0_of_nonpos _ ht]; ring) ?_ (fun t => by
      have := R0_nonneg xi0 t; positivity) (by norm_num [xi0]) ?_
  · intro t ht
    by_cases h0 : t ≤ 0
    · rw [R0_of_nonpos _ h0]; simpa using Bc0_nonneg
    · have ht0 := not_le.1 h0
      have h1 : t ^ 2 ≤ 1 := by nlinarith
      calc t ^ 2 * R0 xi0 t ≤ 1 * R0 xi0 t :=
            mul_le_mul_of_nonneg_right h1 (R0_nonneg _ _)
        _ ≤ Bc0 := by rw [one_mul]; exact R0_le' t
  · intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
    have := R0_tail' ht
    calc t ^ 2 * R0 xi0 t ≤ t ^ 2 * (Kc0 * t ^ (-(1 / xi0) - 3)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = Kc0 * t ^ (-(1 / xi0) - 1) := by
          rw [show -(1 / xi0) - 1 = 2 + (-(1 / xi0) - 3) by ring,
            Real.rpow_add ht0, show (t : ℝ) ^ (2 : ℝ) = t ^ 2 by norm_cast]
          ring


theorem alpha_pos : (0 : ℝ) < xi0 / sg0 := by norm_num [xi0, sg0]

theorem integral_Rg_le : ∫ z, Rg xi0 sg0 mu0 z ≤ 3.3e6 := by
  have hα := alpha_pos.ne'
  have e : (fun z => Rg xi0 sg0 mu0 z) = fun z => (1 / sg0) * (xi0 / sg0) ^ 2 *
      R0 xi0 (xi0 / sg0 * z + (1 - xi0 * mu0 / sg0)) := funext fun z => Rg_eq _ _ _ z
  rw [e, integral_const_mul, integral_affine (R0 xi0) hα, abs_of_pos (inv_pos.2 alpha_pos)]
  have h := integral_R0_le
  have hc : 0 ≤ (1 / sg0) * (xi0 / sg0) ^ 2 * (xi0 / sg0)⁻¹ := by
    have := alpha_pos; have : (0 : ℝ) < sg0 := by norm_num [sg0]
    positivity
  calc (1 / sg0) * (xi0 / sg0) ^ 2 * ((xi0 / sg0)⁻¹ * ∫ t, R0 xi0 t)
      = ((1 / sg0) * (xi0 / sg0) ^ 2 * (xi0 / sg0)⁻¹) * ∫ t, R0 xi0 t := by ring
    _ ≤ ((1 / sg0) * (xi0 / sg0) ^ 2 * (xi0 / sg0)⁻¹) *
          (Bc0 + Kc0 * (-1 / ((-(1 / xi0) - 3) + 1))) := mul_le_mul_of_nonneg_left h hc
    _ ≤ 3.3e6 := by norm_num [Bc0, Kc0, xi0, sg0]

theorem integral_sq_Rg_le : ∫ z, z ^ 2 * Rg xi0 sg0 mu0 z ≤ 4e4 := by
  have hα := alpha_pos.ne'
  have hαp := alpha_pos
  set α := xi0 / sg0 with hαdef
  set β := 1 - xi0 * mu0 / sg0 with hβdef
  have e : (fun z => z ^ 2 * Rg xi0 sg0 mu0 z) = fun z => (1 / sg0) * α ^ 2 *
      (fun t => ((t - β) / α) ^ 2 * R0 xi0 t) (α * z + β) := by
    funext z
    rw [Rg_eq]
    simp only
    have : (α * z + β - β) / α = z := by field_simp; ring
    rw [this]; ring
  rw [e, integral_const_mul, integral_affine (fun t => ((t - β) / α) ^ 2 * R0 xi0 t) hα,
    abs_of_pos (inv_pos.2 hαp)]
  have hg : Integrable (fun t => 2 / α ^ 2 * (t ^ 2 * R0 xi0 t + β ^ 2 * R0 xi0 t)) :=
    ((integrable_sq_mul_R0 (by norm_num [xi0]) (by norm_num [xi0])).add
      ((integrable_R0 (by norm_num [xi0]) (by norm_num [xi0])).const_mul (β ^ 2))).const_mul _
  have hf : ∫ t, ((t - β) / α) ^ 2 * R0 xi0 t ≤
      ∫ t, 2 / α ^ 2 * (t ^ 2 * R0 xi0 t + β ^ 2 * R0 xi0 t) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun t => ?_) hg
      (Eventually.of_forall fun t => ?_)
    · exact mul_nonneg (sq_nonneg _) (R0_nonneg _ _)
    · have h0 := R0_nonneg xi0 t
      have : ((t - β) / α) ^ 2 ≤ 2 / α ^ 2 * (t ^ 2 + β ^ 2) := by
        rw [div_pow, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
        nlinarith [sq_nonneg (t + β)]
      calc ((t - β) / α) ^ 2 * R0 xi0 t ≤ 2 / α ^ 2 * (t ^ 2 + β ^ 2) * R0 xi0 t :=
            mul_le_mul_of_nonneg_right this h0
        _ = _ := by ring
  have hsum : ∫ t, 2 / α ^ 2 * (t ^ 2 * R0 xi0 t + β ^ 2 * R0 xi0 t) =
      2 / α ^ 2 * ((∫ t, t ^ 2 * R0 xi0 t) + β ^ 2 * ∫ t, R0 xi0 t) := by
    rw [integral_const_mul, integral_add
      (integrable_sq_mul_R0 (by norm_num [xi0]) (by norm_num [xi0]))
      ((integrable_R0 (by norm_num [xi0]) (by norm_num [xi0])).const_mul (β ^ 2)),
      integral_const_mul]
  have h2 := integral_sq_R0_le
  have h0 := integral_R0_le
  have hc : 0 ≤ (1 / sg0) * α ^ 2 * α⁻¹ := by
    have : (0 : ℝ) < sg0 := by norm_num [sg0]
    positivity
  have hβ2 : 0 ≤ β ^ 2 := sq_nonneg _
  calc (1 / sg0) * α ^ 2 * (α⁻¹ * ∫ t, ((t - β) / α) ^ 2 * R0 xi0 t)
      = ((1 / sg0) * α ^ 2 * α⁻¹) * ∫ t, ((t - β) / α) ^ 2 * R0 xi0 t := by ring
    _ ≤ ((1 / sg0) * α ^ 2 * α⁻¹) *
          (2 / α ^ 2 * ((Bc0 + Kc0 * (-1 / ((-(1 / xi0) - 1) + 1))) +
            β ^ 2 * (Bc0 + Kc0 * (-1 / ((-(1 / xi0) - 3) + 1))))) := by
        refine mul_le_mul_of_nonneg_left (hf.trans ?_) hc
        rw [hsum]
        have : 0 ≤ 2 / α ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_left (add_le_add h2 (mul_le_mul_of_nonneg_left h0 hβ2)) this
    _ ≤ 4e4 := by norm_num [Bc0, Kc0, xi0, sg0, mu0, hαdef, hβdef]


theorem Gc_mono : Monotone Gc := by
  refine monotone_of_deriv_nonneg (fun x => (hasDerivAt_Gc x).differentiableAt) fun x => ?_
  rw [(hasDerivAt_Gc x).deriv]; exact gg_nonneg x

theorem integral_gg_tail_le {X s Yq : ℝ} (hY : 0 < Yq) (hu : uf Yq ≤ 2 * X - s) :
    ∫ x in Set.Ioi X, gg (2 * x - s) ≤ Yq / 2 := by
  rw [(integral_gg_tail X s).2]
  have h1 := Gc_mono hu
  rw [Gc_uf hY] at h1
  have h2 := Real.add_one_le_exp (-Yq)
  linarith

theorem exp_neg_44_le : Real.exp (-44) ≤ 5e-19 := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h2 : Real.exp 44 = Real.exp 1 ^ 44 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h3 : (2.7 : ℝ) ^ 44 ≤ Real.exp 1 ^ 44 := pow_le_pow_left₀ (by norm_num) h1.le 44
  have h4 : (2e18 : ℝ) ≤ Real.exp 44 := by rw [h2]; exact le_trans (by norm_num) h3
  rw [Real.exp_neg]
  have : (0 : ℝ) < Real.exp 44 := Real.exp_pos _
  rw [inv_le_comm₀ this (by norm_num)]
  refine le_trans ?_ h4
  norm_num

/- The contribution of large `s` to the right tail. -/
theorem crude_tail_le :
    ∫⁻ s in Set.Ioi (60 : ℝ), ENNReal.ofReal (exponentialPDFReal lam0 s *
      ((4 * (∫ z, z ^ 2 * Rg xi0 sg0 mu0 z) + 4 * s ^ 2 * (∫ z, Rg xi0 sg0 mu0 z) + 2) /
        (1 - 1 / 2) ^ 2)) ≤ ENNReal.ofReal 1e-9 := by
  have hJ0 := integral_Rg_le
  have hJ2 := integral_sq_Rg_le
  have hJ0n : 0 ≤ ∫ z, Rg xi0 sg0 mu0 z :=
    integral_nonneg fun z => Rg_nonneg (by norm_num [sg0]) z
  have hJ2n : 0 ≤ ∫ z, z ^ 2 * Rg xi0 sg0 mu0 z :=
    integral_nonneg fun z => mul_nonneg (sq_nonneg z) (Rg_nonneg (by norm_num [sg0]) z)
  have hlam : (0 : ℝ) < lam0 := by norm_num [lam0]
  set C : ℝ := 640008 + 8 * 5.28e7 / lam0 ^ 2 with hC
  have hpt : ∀ s ∈ Set.Ioi (60 : ℝ), exponentialPDFReal lam0 s *
      ((4 * (∫ z, z ^ 2 * Rg xi0 sg0 mu0 z) + 4 * s ^ 2 * (∫ z, Rg xi0 sg0 mu0 z) + 2) /
        (1 - 1 / 2) ^ 2) ≤ lam0 * C * Real.exp (-(lam0 / 2) * s) := by
    intro s hs
    have hs0 : (0 : ℝ) ≤ s := by have := hs.out; linarith
    have hu : 0 ≤ lam0 * s / 2 := by positivity
    have hq := Real.quadratic_le_exp_of_nonneg hu
    have he1 : 1 ≤ Real.exp (lam0 * s / 2) := by
      have := Real.add_one_le_exp (lam0 * s / 2); linarith
    have hs2 : s ^ 2 ≤ 8 / lam0 ^ 2 * Real.exp (lam0 * s / 2) := by
      have : (lam0 * s / 2) ^ 2 / 2 ≤ Real.exp (lam0 * s / 2) := by nlinarith
      have h' : s ^ 2 = 8 / lam0 ^ 2 * ((lam0 * s / 2) ^ 2 / 2) := by field_simp; ring
      rw [h']
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have hpdf : exponentialPDFReal lam0 s = lam0 * Real.exp (-(lam0 * s)) := by
      rw [exponentialPDFReal_eq, ite_eq_left hs0]
    have hbound : (4 * (∫ z, z ^ 2 * Rg xi0 sg0 mu0 z) + 4 * s ^ 2 * (∫ z, Rg xi0 sg0 mu0 z) + 2) /
        (1 - 1 / 2) ^ 2 ≤ C * Real.exp (lam0 * s / 2) := by
      have h1 : (4 * (∫ z, z ^ 2 * Rg xi0 sg0 mu0 z) + 4 * s ^ 2 * (∫ z, Rg xi0 sg0 mu0 z) + 2) /
          (1 - 1 / 2) ^ 2 ≤ 640008 + 5.28e7 * s ^ 2 := by
        norm_num
        nlinarith [mul_le_mul_of_nonneg_left hJ0 (sq_nonneg s)]
      have h2 : 640008 + 5.28e7 * s ^ 2 ≤ C * Real.exp (lam0 * s / 2) := by
        rw [hC]
        have a1 : (640008 : ℝ) ≤ 640008 * Real.exp (lam0 * s / 2) := by nlinarith
        have a2 : 5.28e7 * s ^ 2 ≤ 8 * 5.28e7 / lam0 ^ 2 * Real.exp (lam0 * s / 2) := by
          have := mul_le_mul_of_nonneg_left hs2 (by norm_num : (0 : ℝ) ≤ 5.28e7)
          calc 5.28e7 * s ^ 2 ≤ 5.28e7 * (8 / lam0 ^ 2 * Real.exp (lam0 * s / 2)) := this
            _ = _ := by ring
        nlinarith
      exact h1.trans h2
    rw [hpdf]
    calc lam0 * Real.exp (-(lam0 * s)) * _ ≤ lam0 * Real.exp (-(lam0 * s)) *
          (C * Real.exp (lam0 * s / 2)) := mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = lam0 * C * Real.exp (-(lam0 / 2) * s) := by
          have : Real.exp (-(lam0 * s)) * Real.exp (lam0 * s / 2) = Real.exp (-(lam0 / 2) * s) := by
            rw [← Real.exp_add]; congr 1; ring
          calc _ = lam0 * C * (Real.exp (-(lam0 * s)) * Real.exp (lam0 * s / 2)) := by ring
            _ = _ := by rw [this]
  have hint : IntegrableOn (fun s => lam0 * C * Real.exp (-(lam0 / 2) * s)) (Set.Ioi 60) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(lam0 / 2) < 0) 60).const_mul _
  calc _ ≤ ∫⁻ s in Set.Ioi (60 : ℝ), ENNReal.ofReal (lam0 * C * Real.exp (-(lam0 / 2) * s)) :=
        setLIntegral_mono' measurableSet_Ioi fun s hs => ENNReal.ofReal_le_ofReal (hpt s hs)
    _ = ENNReal.ofReal (∫ s in Set.Ioi (60 : ℝ), lam0 * C * Real.exp (-(lam0 / 2) * s)) :=
        (ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioi
          fun s _ => by positivity)).symm
    _ ≤ ENNReal.ofReal 1e-9 := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(lam0 / 2) < 0)]
        have h44 := exp_neg_44_le
        have hexp : Real.exp (-(lam0 / 2) * 60) ≤ Real.exp (-44) :=
          Real.exp_le_exp.2 (by norm_num [lam0])
        have hC0 : 0 ≤ C := by rw [hC]; positivity
        have e : lam0 * C * (-Real.exp (-(lam0 / 2) * 60) / -(lam0 / 2)) =
            2 * C * Real.exp (-(lam0 / 2) * 60) := by field_simp
        rw [e]
        have hCle : C ≤ 2e8 := by rw [hC]; norm_num [lam0]
        calc 2 * C * Real.exp (-(lam0 / 2) * 60) ≤ 2 * 2e8 * 5e-19 := by
              have := Real.exp_pos (-(lam0 / 2) * 60)
              have h5 : Real.exp (-(lam0 / 2) * 60) ≤ 5e-19 := hexp.trans h44
              exact mul_le_mul (by linarith) h5 this.le (by norm_num)
          _ ≤ 1e-9 := by norm_num


/- The right tail of the Fisher integrand. -/
theorem TR_lintegral {X Yq : ℝ} (hX : 99 ≤ 2 * X) (hY : 0 < Yq) (hu : uf Yq ≤ 39) :
    ∫⁻ x in Set.Ioi X, ENNReal.ofReal (fam' lam0 xi0 sg0 mu0 (1 / 2) x ^ 2 /
      fam lam0 xi0 sg0 mu0 (1 / 2) x) ≤
      ENNReal.ofReal (Yq / 2 * (8 * (1.32 ^ 2 + 2 * 1.32 * (2.32 / 39) / lam0 +
        (2.32 / 39) ^ 2 * (2 / lam0 ^ 2))) + 1e-9) := by
  have hξ : (0 : ℝ) < xi0 := by norm_num [xi0]
  have hξ1 : xi0 ≤ 1 := by norm_num [xi0]
  have hσ : (0 : ℝ) < sg0 := by norm_num [sg0]
  have hlam : (0 : ℝ) < lam0 := by norm_num [lam0]
  have h1 := tail_lintegral_le (lam := lam0) (μ := mu0) hξ hξ1 hσ hlam (p := 1 / 2)
    (by norm_num) (measurableSet_Ioi (a := X)) 60
    (fun x s => 8 * gg (2 * x - s) * (1.32 + 2.32 * s / 39) ^ 2)
    (fun s hs hs60 x hx => by
      have hx' : X < x := hx
      exact sc_right_le hs (by linarith))
  refine h1.trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by norm_num)]
  refine add_le_add ?_ crude_tail_le
  -- the main part
  have hmeas : Measurable (fun s : ℝ => ENNReal.ofReal (exponentialPDFReal lam0 s *
      (8 * (1.32 + 2.32 * s / 39) ^ 2))) :=
    ((measurable_exponentialPDFReal lam0).mul (by fun_prop)).ennreal_ofReal
  have hpt : ∀ s ∈ Set.Iic (60 : ℝ), ∫⁻ x in Set.Ioi X, ENNReal.ofReal (exponentialPDFReal lam0 s *
      (8 * gg (2 * x - s) * (1.32 + 2.32 * s / 39) ^ 2)) ≤
      ENNReal.ofReal (exponentialPDFReal lam0 s * (8 * (1.32 + 2.32 * s / 39) ^ 2)) *
        ENNReal.ofReal (Yq / 2) := by
    intro s hs60
    by_cases hs0 : 0 ≤ s
    · have hwn := exponentialPDFReal_nonneg' hlam.le s
      have ha : 0 ≤ exponentialPDFReal lam0 s * (8 * (1.32 + 2.32 * s / 39) ^ 2) := by positivity
      have e : ∀ x, ENNReal.ofReal (exponentialPDFReal lam0 s *
          (8 * gg (2 * x - s) * (1.32 + 2.32 * s / 39) ^ 2)) =
          ENNReal.ofReal (exponentialPDFReal lam0 s * (8 * (1.32 + 2.32 * s / 39) ^ 2)) *
            ENNReal.ofReal (gg (2 * x - s)) := by
        intro x
        rw [← ENNReal.ofReal_mul ha]; congr 1; ring
      simp_rw [e]
      rw [lintegral_const_mul _ (by
        have : Measurable (fun x : ℝ => gg (2 * x - s)) :=
          (measurable_of_hasDerivAt hasDerivAt_gg).comp (by fun_prop)
        exact this.ennreal_ofReal)]
      refine mul_le_mul' le_rfl ?_
      obtain ⟨hI, hv⟩ := integral_gg_tail X s
      rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_restrict_of_forall_mem measurableSet_Ioi
        fun x _ => gg_nonneg _)]
      refine ENNReal.ofReal_le_ofReal (integral_gg_tail_le hY ?_)
      have := Set.mem_Iic.1 hs60
      linarith
    · have : exponentialPDFReal lam0 s = 0 := by rw [exponentialPDFReal_eq, ite_eq_right hs0]
      simp [this]
  have hint : Integrable (fun s => exponentialPDFReal lam0 s * (8 * (1.32 + 2.32 * s / 39) ^ 2)) :=
      by
    have a0 := (integrable_exponentialPDFReal hlam).const_mul (8 * 1.32 ^ 2)
    have a1 := (integrable_mul_exponentialPDFReal (r := lam0) hlam).const_mul
      (8 * (2 * 1.32 * (2.32 / 39)))
    have a2 := (integrable_sq_mul_exponentialPDFReal (r := lam0) hlam).const_mul
      (8 * (2.32 / 39) ^ 2)
    refine ((a0.add a1).add a2).congr (Eventually.of_forall fun s => ?_)
    simp only [Pi.add_apply]; ring
  have hval : ∫ s, exponentialPDFReal lam0 s * (8 * (1.32 + 2.32 * s / 39) ^ 2) =
      8 * (1.32 ^ 2 + 2 * 1.32 * (2.32 / 39) / lam0 + (2.32 / 39) ^ 2 * (2 / lam0 ^ 2)) := by
    have a0 := (integrable_exponentialPDFReal hlam).const_mul (8 * 1.32 ^ 2)
    have a1 := (integrable_mul_exponentialPDFReal (r := lam0) hlam).const_mul
      (8 * (2 * 1.32 * (2.32 / 39)))
    have a2 := (integrable_sq_mul_exponentialPDFReal (r := lam0) hlam).const_mul
      (8 * (2.32 / 39) ^ 2)
    have e : (fun s => exponentialPDFReal lam0 s * (8 * (1.32 + 2.32 * s / 39) ^ 2)) =
        fun s => (8 * 1.32 ^ 2) * exponentialPDFReal lam0 s +
          (8 * (2 * 1.32 * (2.32 / 39))) * (s * exponentialPDFReal lam0 s) +
          (8 * (2.32 / 39) ^ 2) * (s ^ 2 * exponentialPDFReal lam0 s) := by
      funext s; ring
    have a01 : Integrable (fun s => 8 * 1.32 ^ 2 * exponentialPDFReal lam0 s +
        8 * (2 * 1.32 * (2.32 / 39)) * (s * exponentialPDFReal lam0 s)) := a0.add a1
    rw [e, integral_add a01 a2, integral_add a0 a1, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_pdf_eq_one]
    have h1 : ∫ s, s * exponentialPDFReal lam0 s = 1 / lam0 := by
      rw [← integral_pdf_mul_s]; congr 1; funext s; ring
    have h2 : ∫ s, s ^ 2 * exponentialPDFReal lam0 s = 2 / lam0 ^ 2 := by
      rw [← integral_pdf_mul_sq]; congr 1; funext s; ring
    rw [h1, h2]; field_simp
  calc ∫⁻ s in Set.Iic (60 : ℝ), ∫⁻ x in Set.Ioi X, ENNReal.ofReal (exponentialPDFReal lam0 s *
        (8 * gg (2 * x - s) * (1.32 + 2.32 * s / 39) ^ 2))
      ≤ ∫⁻ s in Set.Iic (60 : ℝ), ENNReal.ofReal (exponentialPDFReal lam0 s *
          (8 * (1.32 + 2.32 * s / 39) ^ 2)) * ENNReal.ofReal (Yq / 2) :=
        setLIntegral_mono' measurableSet_Iic hpt
    _ ≤ ∫⁻ s, ENNReal.ofReal (exponentialPDFReal lam0 s *
          (8 * (1.32 + 2.32 * s / 39) ^ 2)) * ENNReal.ofReal (Yq / 2) :=
        setLIntegral_le_lintegral _ _
    _ = (∫⁻ s, ENNReal.ofReal (exponentialPDFReal lam0 s * (8 * (1.32 + 2.32 * s / 39) ^ 2))) *
          ENNReal.ofReal (Yq / 2) := lintegral_mul_const _ hmeas
    _ = ENNReal.ofReal (∫ s, exponentialPDFReal lam0 s * (8 * (1.32 + 2.32 * s / 39) ^ 2)) *
          ENNReal.ofReal (Yq / 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun s =>
          mul_nonneg (exponentialPDFReal_nonneg' hlam.le s) (by positivity))]
    _ = ENNReal.ofReal (Yq / 2 * (8 * (1.32 ^ 2 + 2 * 1.32 * (2.32 / 39) / lam0 +
          (2.32 / 39) ^ 2 * (2 / lam0 ^ 2)))) := by
        rw [hval, ← ENNReal.ofReal_mul (by positivity), mul_comm]


theorem TR_bound {X Yq : ℝ} (hX : 99 ≤ 2 * X) (hY : 0 < Yq) (hYq : Yq ≤ 3e-4)
    (hu : uf Yq ≤ 39) : ∫ x in Set.Ioi X, gh x ^ 2 / fh x ≤ 0.0025 := by
  refine setIntegral_F_le (by norm_num) ((TR_lintegral hX hY hu).trans
    (ENNReal.ofReal_le_ofReal ?_))
  have hc : 0 ≤ 8 * (1.32 ^ 2 + 2 * 1.32 * (2.32 / 39) / lam0 +
      (2.32 / 39) ^ 2 * (2 / lam0 ^ 2)) := by norm_num [lam0]
  calc Yq / 2 * (8 * (1.32 ^ 2 + 2 * 1.32 * (2.32 / 39) / lam0 +
        (2.32 / 39) ^ 2 * (2 / lam0 ^ 2))) + 1e-9
      ≤ 3e-4 / 2 * (8 * (1.32 ^ 2 + 2 * 1.32 * (2.32 / 39) / lam0 +
        (2.32 / 39) ^ 2 * (2 / lam0 ^ 2))) + 1e-9 := by
        have := mul_le_mul_of_nonneg_right (by linarith : Yq / 2 ≤ 3e-4 / 2) hc
        linarith
    _ ≤ 0.0025 := by norm_num [lam0]

end Domains.Biology.ShapeConformationalRatio.Half
