/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ShapeConformationalRatio.YMap
public import Domains.Biology.ShapeConformationalRatio.Conv2

/-! # Panel recursion for `A` and `B` -/

@[expose] public section

open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ShapeConformationalRatio.Half

open Domains.Biology.ShapeConformationalRatio.GevCore
open Domains.Biology.ShapeConformationalRatio.Conv

/- `t = y ^ (-ξ)`. -/
def tf (y : ℝ) : ℝ := y ^ (-xi0)

theorem tf_pos {y : ℝ} (hy : 0 < y) : 0 < tf y := Real.rpow_pos_of_pos hy _

theorem tf_anti {y z : ℝ} (hy : 0 < y) (hyz : y ≤ z) : tf z ≤ tf y := by
  unfold tf
  exact Real.rpow_le_rpow_of_nonpos hy hyz (by norm_num)

theorem uf_eq (y : ℝ) : uf y = mu0 + sg0 / xi0 * (tf y - 1) := rfl

theorem uf_anti {y z : ℝ} (hy : 0 < y) (hyz : y ≤ z) : uf z ≤ uf y := by
  rw [uf_eq, uf_eq]
  have := tf_anti hy hyz
  have h : 0 ≤ sg0 / xi0 := by norm_num
  nlinarith

theorem uf_strictAnti {y z : ℝ} (hy : 0 < y) (hyz : y < z) : uf z < uf y := by
  rw [uf_eq, uf_eq]
  have : tf z < tf y := by
    unfold tf
    exact Real.rpow_lt_rpow_of_neg hy hyz (by norm_num)
  have h : 0 < sg0 / xi0 := by norm_num
  nlinarith

theorem continuousOn_uf : ContinuousOn uf (Set.Ioi 0) := fun _y hy =>
  (hasDerivAt_uf hy).continuousAt.continuousWithinAt

/- Every value strictly inside a panel comes from a `y` in the panel. -/
theorem exists_y_of_mem {yb ya v : ℝ} (hyb : 0 < yb) (hba : yb ≤ ya) (hv1 : uf ya ≤ v)
    (hv2 : v ≤ uf yb) : ∃ y ∈ Set.Icc yb ya, uf y = v := by
  have hc : ContinuousOn uf (Set.Icc yb ya) :=
    continuousOn_uf.mono (fun y hy => lt_of_lt_of_le hyb hy.1)
  have := intermediate_value_Icc' hba hc
  exact this ⟨hv1, hv2⟩

theorem gg_uf_eq_t {y : ℝ} (hy : 0 < y) : gg (uf y) = y * Real.exp (-y) / (sg0 * tf y) := by
  rw [gg_uf hy]
  have : y ^ (1 + xi0) = y / tf y := by
    unfold tf
    rw [Real.rpow_neg hy.le, Real.rpow_add hy, Real.rpow_one]
    field_simp
  rw [this]
  have := tf_pos hy
  field_simp

theorem gg_uf_bounds {yb ya y : ℝ} (hyb : 0 < yb) (hy1 : yb ≤ y) (hy2 : y ≤ ya) :
    yb * Real.exp (-ya) / (sg0 * tf yb) ≤ gg (uf y) ∧
      gg (uf y) ≤ ya * Real.exp (-yb) / (sg0 * tf ya) := by
  have hy : 0 < y := lt_of_lt_of_le hyb hy1
  have hya : 0 < ya := lt_of_lt_of_le hy hy2
  rw [gg_uf_eq_t hy]
  have e1 : Real.exp (-ya) ≤ Real.exp (-y) := Real.exp_le_exp.2 (by linarith)
  have e2 : Real.exp (-y) ≤ Real.exp (-yb) := Real.exp_le_exp.2 (by linarith)
  have t1 : tf ya ≤ tf y := tf_anti hy hy2
  have t2 : tf y ≤ tf yb := tf_anti hyb hy1
  have p1 := tf_pos hyb
  have p2 := tf_pos hy
  have p3 := tf_pos hya
  have hσ : (0 : ℝ) < sg0 := by norm_num
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : yb * Real.exp (-ya) ≤ y * Real.exp (-y) :=
      mul_le_mul hy1 e1 (Real.exp_pos _).le hy.le
    have h2 : 0 ≤ yb * Real.exp (-ya) := by positivity
    calc yb * Real.exp (-ya) * (sg0 * tf y) ≤ yb * Real.exp (-ya) * (sg0 * tf yb) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t2 hσ.le) h2
      _ ≤ y * Real.exp (-y) * (sg0 * tf yb) := by
          exact mul_le_mul_of_nonneg_right this (by positivity)
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : y * Real.exp (-y) ≤ ya * Real.exp (-yb) :=
      mul_le_mul hy2 e2 (Real.exp_pos _).le hya.le
    calc y * Real.exp (-y) * (sg0 * tf ya) ≤ ya * Real.exp (-yb) * (sg0 * tf ya) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ ya * Real.exp (-yb) * (sg0 * tf y) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t1 hσ.le) (by positivity)


theorem gg'_uf {y : ℝ} (hy : 0 < y) :
    gg' (uf y) = gg (uf y) * (y - 1 - xi0) / (sg0 * tf y) := by
  have h1 := (hasDerivAt_gg (uf y)).comp y (hasDerivAt_uf hy)
  have h2 : HasDerivAt (fun z : ℝ => z ^ (1 + xi0) * Real.exp (-z) / sg0)
      (((1 + xi0) * y ^ (1 + xi0 - 1) * Real.exp (-y) + y ^ (1 + xi0) * (-Real.exp (-y))) / sg0)
      y := by
    have a := (Real.hasDerivAt_rpow_const (x := y) (p := 1 + xi0) (Or.inl hy.ne'))
    have b := (hasDerivAt_id y).neg.exp
    exact ((a.mul b).div_const sg0).congr_deriv (by simp)
  have h3 : HasDerivAt (gg ∘ uf) (((1 + xi0) * y ^ (1 + xi0 - 1) * Real.exp (-y) +
      y ^ (1 + xi0) * (-Real.exp (-y))) / sg0) y := by
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hy] with z hz
    exact gg_uf hz
  have h4 := h1.unique h3
  have p1 : y ^ (1 + xi0 - 1) = 1 / tf y := by
    unfold tf
    rw [add_sub_cancel_left, Real.rpow_neg hy.le]; simp
  have p2 : y ^ (-xi0 - 1) = tf y / y := by
    unfold tf
    rw [Real.rpow_sub hy, Real.rpow_one]
  have p3 : y ^ (1 + xi0) = y / tf y := by
    unfold tf
    rw [Real.rpow_neg hy.le, Real.rpow_add hy, Real.rpow_one]
    field_simp
  have hT := tf_pos hy
  rw [p2] at h4
  rw [p1, p3] at h4
  have hσ : (sg0 : ℝ) ≠ 0 := by norm_num
  rw [gg_uf_eq_t hy]
  field_simp at h4 ⊢
  nlinarith [h4]


theorem continuous_gg : Continuous gg := continuous_iff_continuousAt.2 fun x =>
  (hasDerivAt_gg x).continuousAt

theorem gg_nonneg (x : ℝ) : 0 ≤ gg x := gev_nonneg (by norm_num) x

theorem Aw_nonneg (W : ℝ) : 0 ≤ Aw W := by
  unfold Aw cv0
  exact integral_nonneg fun s => mul_nonneg (exponentialPDFReal_nonneg' (by norm_num) s)
    (gg_nonneg _)

theorem Bw_nonneg (W : ℝ) : 0 ≤ Bw W := by
  unfold Bw cv1
  refine integral_nonneg fun s => ?_
  by_cases hs : 0 ≤ s
  · exact mul_nonneg (exponentialPDFReal_nonneg' (by norm_num) s) (mul_nonneg hs (gg_nonneg _))
  · have : exponentialPDFReal lam0 s = 0 := by
      rw [exponentialPDFReal_eq, ite_eq_right hs]
    simp only [this, zero_mul]
    exact le_rfl

theorem continuous_Aw : Continuous Aw :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_Aw x).continuousAt

theorem continuous_Bw : Continuous Bw :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_Bw x).continuousAt

theorem Aw_split {a τ : ℝ} (hτ : 0 ≤ τ) :
    Aw (a + τ) = (∫ s in (0 : ℝ)..τ, lam0 * Real.exp (-(lam0 * s)) * gg (a + τ - s)) +
      Real.exp (-(lam0 * τ)) * Aw a :=
  cv0_split (by norm_num) (measurable_of_hasDerivAt hasDerivAt_gg) abs_gg_le hτ

theorem Bw_split {a τ : ℝ} (hτ : 0 ≤ τ) :
    Bw (a + τ) = (∫ s in (0 : ℝ)..τ, lam0 * Real.exp (-(lam0 * s)) * (s * gg (a + τ - s))) +
      Real.exp (-(lam0 * τ)) * (Bw a + τ * Aw a) :=
  cv1_split (by norm_num) (measurable_of_hasDerivAt hasDerivAt_gg) abs_gg_le hτ

/- Bounds for `A` over a panel from bounds on `g`. -/
theorem Aw_split_bounds {a τ glo ghi : ℝ} (hτ : 0 ≤ τ)
    (hb : ∀ v, a ≤ v → v ≤ a + τ → glo ≤ gg v ∧ gg v ≤ ghi) :
    glo * (1 - Real.exp (-(lam0 * τ))) ≤ Aw (a + τ) - Real.exp (-(lam0 * τ)) * Aw a ∧
      Aw (a + τ) - Real.exp (-(lam0 * τ)) * Aw a ≤ ghi * (1 - Real.exp (-(lam0 * τ))) := by
  have h := panel0_bounds (lam := lam0) (by norm_num) continuous_gg hτ hb
  rw [Aw_split hτ]
  constructor <;> linarith [h.1, h.2]

theorem E1_le {τ : ℝ} (hτ : 0 ≤ τ) :
    (1 - Real.exp (-(lam0 * τ)) * (1 + lam0 * τ)) / lam0 ≤ lam0 * τ ^ 2 / 2 := by
  rw [← integral_exp_mul_panel (by norm_num : (0 : ℝ) < lam0)]
  have h : ∫ s in (0 : ℝ)..τ, lam0 * s = lam0 * τ ^ 2 / 2 := by
    rw [intervalIntegral.integral_const_mul]; simp [integral_id]; ring
  rw [← h]
  refine intervalIntegral.integral_mono_on hτ (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop) fun s hs => ?_
  have : Real.exp (-(lam0 * s)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by have : (0 : ℝ) ≤ lam0 * s := mul_nonneg (by norm_num) hs.1; linarith)
  have hs0 := hs.1
  nlinarith [mul_nonneg hs0 (by norm_num : (0 : ℝ) ≤ lam0)]

theorem Bw_split_bounds {a τ glo ghi : ℝ} (hτ : 0 ≤ τ)
    (hb : ∀ v, a ≤ v → v ≤ a + τ → glo ≤ gg v ∧ gg v ≤ ghi) :
    glo * ((1 - Real.exp (-(lam0 * τ)) * (1 + lam0 * τ)) / lam0) ≤
        Bw (a + τ) - Real.exp (-(lam0 * τ)) * (Bw a + τ * Aw a) ∧
      Bw (a + τ) - Real.exp (-(lam0 * τ)) * (Bw a + τ * Aw a) ≤
        ghi * ((1 - Real.exp (-(lam0 * τ)) * (1 + lam0 * τ)) / lam0) := by
  have h := panel1_bounds (lam := lam0) (by norm_num) continuous_gg hτ hb
  rw [Bw_split hτ]
  constructor <;> linarith [h.1, h.2]


theorem panel_A {yb ya : ℝ} (hyb : 0 < yb) (hba : yb ≤ ya) :
    Aw (uf yb) = Real.exp (-(lam0 * (uf yb - uf ya))) * Aw (uf ya) +
      lam0 * Real.exp (-(lam0 * uf yb)) * ∫ y in yb..ya, Hf y := by
  have h := panel_identity hyb hba
  unfold Phi at h
  have e1 : Real.exp (-(lam0 * uf yb)) * Real.exp (lam0 * uf yb) = 1 := by
    rw [← Real.exp_add]; simp
  have e2 : Real.exp (-(lam0 * (uf yb - uf ya))) =
      Real.exp (-(lam0 * uf yb)) * Real.exp (lam0 * uf ya) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e2]
  have h' : Real.exp (lam0 * uf yb) * Aw (uf yb) =
      Real.exp (lam0 * uf ya) * Aw (uf ya) + lam0 * ∫ y in yb..ya, Hf y := by linarith
  calc Aw (uf yb) = Real.exp (-(lam0 * uf yb)) * (Real.exp (lam0 * uf yb) * Aw (uf yb)) := by
        rw [← mul_assoc, e1, one_mul]
    _ = Real.exp (-(lam0 * uf yb)) * (Real.exp (lam0 * uf ya) * Aw (uf ya) +
          lam0 * ∫ y in yb..ya, Hf y) := by rw [h']
    _ = _ := by ring

theorem Apart_bounds {a b W glo ghi : ℝ} (haW : a ≤ W) (hWb : W ≤ b)
    (hb : ∀ v, a ≤ v → v ≤ b → glo ≤ gg v ∧ gg v ≤ ghi) :
    min (Aw a) glo ≤ Aw W ∧ Aw W ≤ max (Aw a) ghi := by
  have hτ : 0 ≤ W - a := by linarith
  have h := Aw_split_bounds (a := a) (τ := W - a) (glo := glo) (ghi := ghi) hτ
    (fun v h1 h2 => hb v h1 (by linarith))
  rw [show a + (W - a) = W by ring] at h
  set q := Real.exp (-(lam0 * (W - a))) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.2 (by
    have : (0 : ℝ) ≤ lam0 * (W - a) := mul_nonneg (by norm_num) hτ
    linarith)
  constructor
  · have hm1 : min (Aw a) glo ≤ Aw a := min_le_left _ _
    have hm2 : min (Aw a) glo ≤ glo := min_le_right _ _
    nlinarith [h.1, mul_le_mul_of_nonneg_left hm1 hq0.le,
      mul_le_mul_of_nonneg_left hm2 (sub_nonneg.2 hq1)]
  · have hm1 : Aw a ≤ max (Aw a) ghi := le_max_left _ _
    have hm2 : ghi ≤ max (Aw a) ghi := le_max_right _ _
    nlinarith [h.2, mul_le_mul_of_nonneg_left hm1 hq0.le,
      mul_le_mul_of_nonneg_left hm2 (sub_nonneg.2 hq1)]

theorem Bpart_bound {a b W ghi : ℝ} (haW : a ≤ W) (hWb : W ≤ b) (hg : 0 ≤ ghi)
    (hb : ∀ v, a ≤ v → v ≤ b → gg v ≤ ghi) :
    Bw W ≤ Bw a + (b - a) * Aw a + ghi * (lam0 * (b - a) ^ 2 / 2) := by
  have hτ : 0 ≤ W - a := by linarith
  have h := Bw_split_bounds (a := a) (τ := W - a) (glo := 0) (ghi := ghi) hτ
    (fun v h1 h2 => ⟨gg_nonneg v, hb v h1 (by linarith)⟩)
  rw [show a + (W - a) = W by ring] at h
  have hE := E1_le hτ
  have hq0 : 0 < Real.exp (-(lam0 * (W - a))) := Real.exp_pos _
  have hq1 : Real.exp (-(lam0 * (W - a))) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : (0 : ℝ) ≤ lam0 * (W - a) := mul_nonneg (by norm_num) hτ
    linarith)
  have hA := Aw_nonneg a
  have hB := Bw_nonneg a
  have hab : W - a ≤ b - a := by linarith
  have h1 : Real.exp (-(lam0 * (W - a))) * (Bw a + (W - a) * Aw a) ≤ Bw a + (b - a) * Aw a := by
    calc _ ≤ 1 * (Bw a + (W - a) * Aw a) :=
          mul_le_mul_of_nonneg_right hq1 (by positivity)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hab hA]
  have h2 : ghi * ((1 - Real.exp (-(lam0 * (W - a))) * (1 + lam0 * (W - a))) / lam0) ≤
      ghi * (lam0 * (b - a) ^ 2 / 2) := by
    refine mul_le_mul_of_nonneg_left (hE.trans ?_) hg
    have : (W - a) ^ 2 ≤ (b - a) ^ 2 := by nlinarith
    nlinarith [this]
  generalize ((1 - Real.exp (-(lam0 * (W - a))) * (1 + lam0 * (W - a))) / lam0) = E at *
  generalize Real.exp (-(lam0 * (W - a))) * (Bw a + (W - a) * Aw a) = X at *
  linarith [h.2]

theorem abs_gg'_uf_le {yb ya y : ℝ} (hyb : 0 < yb) (hy1 : yb ≤ y) (hy2 : y ≤ ya) :
    |gg' (uf y)| ≤ (ya * Real.exp (-yb) / (sg0 * tf ya)) * max ya (1 + xi0) / (sg0 * tf ya) := by
  have hy : 0 < y := lt_of_lt_of_le hyb hy1
  have hya : 0 < ya := lt_of_lt_of_le hy hy2
  rw [gg'_uf hy]
  have hg := (gg_uf_bounds hyb hy1 hy2)
  have hg0 := gg_nonneg (uf y)
  have hT1 := tf_pos hya
  have hT2 := tf_pos hy
  have hT3 : tf ya ≤ tf y := tf_anti hy hy2
  have hσ : (0 : ℝ) < sg0 := by norm_num
  rw [abs_div, abs_mul, abs_of_nonneg hg0, abs_of_pos (by positivity : 0 < sg0 * tf y)]
  have hn : |y - 1 - xi0| ≤ max ya (1 + xi0) := by
    rw [abs_le]
    constructor
    · have := le_max_right ya (1 + xi0)
      have hξ : (0 : ℝ) < xi0 := by norm_num
      linarith [hy.le]
    · have := le_max_left ya (1 + xi0)
      have hξ : (0 : ℝ) < xi0 := by norm_num
      linarith
  have hnn : 0 ≤ |y - 1 - xi0| := abs_nonneg _
  calc gg (uf y) * |y - 1 - xi0| / (sg0 * tf y)
      ≤ (ya * Real.exp (-yb) / (sg0 * tf ya)) * max ya (1 + xi0) / (sg0 * tf y) := by
        gcongr
        · exact hg.2
    _ ≤ _ := by
        have : 0 ≤ (ya * Real.exp (-yb) / (sg0 * tf ya)) * max ya (1 + xi0) := by positivity
        exact div_le_div_of_nonneg_left this (by positivity) (by nlinarith)


theorem Apart_lower {a b W glo ghi : ℝ} (haW : a ≤ W) (hWb : W ≤ b)
    (hb : ∀ v, a ≤ v → v ≤ b → glo ≤ gg v ∧ gg v ≤ ghi) :
    min (Aw a) (glo + Real.exp (-(lam0 * (b - a))) * (Aw a - glo)) ≤ Aw W ∧
      Aw W ≤ max (Aw a) (ghi + Real.exp (-(lam0 * (b - a))) * (Aw a - ghi)) := by
  have hτ : 0 ≤ W - a := by linarith
  have h := Aw_split_bounds (a := a) (τ := W - a) (glo := glo) (ghi := ghi) hτ
    (fun v h1 h2 => hb v h1 (by linarith))
  rw [show a + (W - a) = W by ring] at h
  set q' := Real.exp (-(lam0 * (W - a))) with hq'
  set q := Real.exp (-(lam0 * (b - a))) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq'1 : q' ≤ 1 := Real.exp_le_one_iff.2 (by
    have : (0 : ℝ) ≤ lam0 * (W - a) := mul_nonneg (by norm_num) hτ
    linarith)
  have hqq : q ≤ q' := Real.exp_le_exp.2 (by
    have : lam0 * (W - a) ≤ lam0 * (b - a) := mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    linarith)
  constructor
  · -- A W ≥ glo + q' (A a - glo)
    have h1 : glo + q' * (Aw a - glo) ≤ Aw W := by nlinarith [h.1]
    rcases le_total (Aw a) glo with hag | hag
    · -- coefficient negative: min is attained at q' = 1
      have : min (Aw a) (glo + q * (Aw a - glo)) ≤ Aw a := min_le_left _ _
      nlinarith [mul_le_mul_of_nonneg_right hq'1 (sub_nonneg.2 hag)]
    · have : min (Aw a) (glo + q * (Aw a - glo)) ≤ glo + q * (Aw a - glo) := min_le_right _ _
      nlinarith [mul_le_mul_of_nonneg_right hqq (sub_nonneg.2 hag)]
  · have h1 : Aw W ≤ ghi + q' * (Aw a - ghi) := by nlinarith [h.2]
    rcases le_total (Aw a) ghi with hag | hag
    · have : ghi + q * (Aw a - ghi) ≤ max (Aw a) (ghi + q * (Aw a - ghi)) := le_max_right _ _
      nlinarith [mul_le_mul_of_nonneg_right hqq (sub_nonneg.2 hag)]
    · have : Aw a ≤ max (Aw a) (ghi + q * (Aw a - ghi)) := le_max_left _ _
      nlinarith [mul_le_mul_of_nonneg_right hq'1 (sub_nonneg.2 hag)]

theorem Bpart_lower {a b W : ℝ} (haW : a ≤ W) (hWb : W ≤ b) :
    Real.exp (-(lam0 * (b - a))) * Bw a ≤ Bw W := by
  have hτ : 0 ≤ W - a := by linarith
  have h := Bw_split_bounds (a := a) (τ := W - a) (glo := 0) (ghi := 25 / sg0) hτ
    (fun v _ _ => ⟨gg_nonneg v, (le_abs_self _).trans (abs_gg_le v)⟩)
  rw [show a + (W - a) = W by ring] at h
  have hE : 0 ≤ (1 - Real.exp (-(lam0 * (W - a))) * (1 + lam0 * (W - a))) / lam0 := by
    rw [← integral_exp_mul_panel (by norm_num : (0 : ℝ) < lam0)]
    refine intervalIntegral.integral_nonneg hτ fun s hs => ?_
    have := hs.1; positivity
  have hA := Aw_nonneg a
  have hB := Bw_nonneg a
  have hqq : Real.exp (-(lam0 * (b - a))) ≤ Real.exp (-(lam0 * (W - a))) := Real.exp_le_exp.2 (by
    have : lam0 * (W - a) ≤ lam0 * (b - a) := mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    linarith)
  have hq0 := Real.exp_pos (-(lam0 * (W - a)))
  have h1 : 0 ≤ Bw W - Real.exp (-(lam0 * (W - a))) * (Bw a + (W - a) * Aw a) := by
    have := h.1; simpa using this
  have h2 := mul_le_mul_of_nonneg_right hqq hB
  have h3 := mul_nonneg hq0.le (mul_nonneg hτ hA)
  nlinarith [h1, h2, h3]

theorem Pw_diff_ge {a b Alo : ℝ} (hab : a ≤ b) (hA : ∀ W ∈ Set.Icc a b, Alo ≤ Aw W) :
    (b - a) * Alo ≤ Pw b - Pw a := by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b) (f := Pw) (f' := Aw)
    (fun W _ => hasDerivAt_Pw W) (continuous_Aw.intervalIntegrable _ _)
  rw [← this]
  have h2 : ∫ W in a..b, Alo ≤ ∫ W in a..b, Aw W :=
    intervalIntegral.integral_mono_on hab (by simp) (continuous_Aw.intervalIntegrable _ _) hA
  simpa using h2

theorem Pw_diff_le {a b Ahi : ℝ} (hab : a ≤ b) (hA : ∀ W ∈ Set.Icc a b, Aw W ≤ Ahi) :
    Pw b - Pw a ≤ (b - a) * Ahi := by
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b) (f := Pw) (f' := Aw)
    (fun W _ => hasDerivAt_Pw W) (continuous_Aw.intervalIntegrable _ _)
  rw [← this]
  have h2 : ∫ W in a..b, Aw W ≤ ∫ W in a..b, Ahi :=
    intervalIntegral.integral_mono_on hab (continuous_Aw.intervalIntegrable _ _) (by simp) hA
  simpa using h2

end Domains.Biology.ShapeConformationalRatio.Half
