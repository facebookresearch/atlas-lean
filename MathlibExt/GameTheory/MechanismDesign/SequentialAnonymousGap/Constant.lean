/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# The functions `R`, `Q` and the constant `C*`

Jin, Lu, Tang and Xiao, *Tight revenue gaps among simple mechanisms*, Theorem 1 and Fact 1:

* `Rgap x = -x log(1 - x⁻²)`,
* `Q x = -log(1 - x⁻²) - ½ ∑_{k ≥ 1} k⁻² x⁻²ᵏ` (the published series),
* `cStar = 2 + ∫_{(1, ∞)} (1 - exp(-Q x)) dx`, the constant `C*`.

We prove `R' = x Q' < 0` on `(1, ∞)`, the limits of Fact 1, and elementary bounds.
-/

open MeasureTheory Set Filter Real Topology

namespace MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap

export MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
  (Q cStar integrand)

open MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
  (Q_lt_neg_log half_neg_log_le_Q hasDerivAt_Q QDeriv)

/-- `R(x) = -x log(1 - x⁻²)`. -/
noncomputable def Rgap (x : ℝ) : ℝ := -x * log (1 - (x ^ 2)⁻¹)

/-- The derivative of `R`. -/
noncomputable def dRgap (x : ℝ) : ℝ := -log (1 - (x ^ 2)⁻¹) - 2 / (x ^ 2 - 1)


section Elementary

lemma inv_sq_pos {x : ℝ} (hx : 1 < x) : 0 < (x ^ 2)⁻¹ := by positivity

lemma inv_sq_lt_one {x : ℝ} (hx : 1 < x) : (x ^ 2)⁻¹ < 1 := by
  rw [inv_lt_one₀ (by positivity)]; nlinarith

lemma one_sub_inv_sq_pos {x : ℝ} (hx : 1 < x) : 0 < 1 - (x ^ 2)⁻¹ := by
  linarith [inv_sq_lt_one hx]

/-- `-log(1 - u) ≤ u / (1 - u)`. -/
lemma neg_log_one_sub_le {u : ℝ} (hu1 : u < 1) : -log (1 - u) ≤ u / (1 - u) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 / (1 - u) by
    apply div_pos one_pos; linarith)
  rw [one_div, Real.log_inv] at h
  have : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp; ring
  linarith

/-- `u ≤ -log(1 - u)`. -/
lemma le_neg_log_one_sub {u : ℝ} (hu1 : u < 1) : u ≤ -log (1 - u) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 - u by linarith)
  linarith

lemma neg_log_one_sub_inv_sq_pos {x : ℝ} (hx : 1 < x) : 0 < -log (1 - (x ^ 2)⁻¹) := by
  linarith [le_neg_log_one_sub (inv_sq_lt_one hx), inv_sq_pos hx]

lemma neg_log_one_sub_inv_sq_le {x : ℝ} (hx : 1 < x) :
    -log (1 - (x ^ 2)⁻¹) ≤ 1 / (x ^ 2 - 1) := by
  have h := neg_log_one_sub_le (inv_sq_lt_one hx)
  have hx2 : 0 < x ^ 2 - 1 := by nlinarith
  have : (x ^ 2)⁻¹ / (1 - (x ^ 2)⁻¹) = 1 / (x ^ 2 - 1) := by
    field_simp
  linarith

lemma Rgap_pos {x : ℝ} (hx : 1 < x) : 0 < Rgap x := by
  unfold Rgap
  have := neg_log_one_sub_inv_sq_pos hx
  nlinarith

lemma Qgap_le {x : ℝ} (hx : 1 < x) : Q x ≤ -log (1 - (x ^ 2)⁻¹) := (Q_lt_neg_log hx).le

lemma half_le_Qgap {x : ℝ} (hx : 1 < x) : -log (1 - (x ^ 2)⁻¹) / 2 ≤ Q x := half_neg_log_le_Q hx

lemma Qgap_pos {x : ℝ} (hx : 1 < x) : 0 < Q x := by
  linarith [half_le_Qgap hx, neg_log_one_sub_inv_sq_pos hx]

lemma dRgap_neg {x : ℝ} (hx : 1 < x) : dRgap x < 0 := by
  unfold dRgap
  have h := neg_log_one_sub_inv_sq_le hx
  have hx2 : 0 < x ^ 2 - 1 := by nlinarith
  have : 1 / (x ^ 2 - 1) < 2 / (x ^ 2 - 1) := div_lt_div_of_pos_right (by norm_num) hx2
  linarith

end Elementary

section Derivatives

lemma hasDerivAt_inv_sq {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => (y ^ 2)⁻¹) (-(2 * x) / (x ^ 2) ^ 2) x := by
  have := (hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx)
  convert this using 1
  push_cast; ring

lemma hasDerivAt_log_one_sub_inv_sq {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun y : ℝ => log (1 - (y ^ 2)⁻¹))
      ((2 * x) / (x ^ 2) ^ 2 / (1 - (x ^ 2)⁻¹)) x := by
  have h := ((hasDerivAt_inv_sq (by linarith : x ≠ 0)).const_sub 1).log
    (one_sub_inv_sq_pos hx).ne'
  convert h using 1
  ring

theorem hasDerivAt_Rgap {x : ℝ} (hx : 1 < x) : HasDerivAt Rgap (dRgap x) x := by
  have h := ((hasDerivAt_id x).neg).mul (hasDerivAt_log_one_sub_inv_sq hx)
  unfold Rgap dRgap
  convert h using 1
  · funext y; simp only [Pi.mul_apply, Pi.neg_apply, id]
  have hx0 : x ≠ 0 := by linarith
  have hx2 : x ^ 2 - 1 ≠ 0 := by nlinarith
  have h1 : 1 - (x ^ 2)⁻¹ ≠ 0 := (one_sub_inv_sq_pos hx).ne'
  have hs : 1 - (x ^ 2)⁻¹ = (x ^ 2 - 1) / x ^ 2 := by field_simp
  simp only [Pi.neg_apply, id]
  generalize log (1 - (x ^ 2)⁻¹) = L
  rw [hs]
  field_simp
  ring

theorem hasDerivAt_Qgap {x : ℝ} (hx : 1 < x) : HasDerivAt Q (dRgap x / x) x := by
  refine (hasDerivAt_Q hx).congr_deriv ?_
  have hx0 : x ≠ 0 := by linarith
  have hx2 : x ^ 2 - 1 ≠ 0 := by nlinarith
  unfold QDeriv dRgap
  field_simp
  ring

theorem dRgap_div_neg {x : ℝ} (hx : 1 < x) : dRgap x / x < 0 :=
  div_neg_of_neg_of_pos (dRgap_neg hx) (by linarith)

lemma continuousOn_Rgap : ContinuousOn Rgap (Ioi 1) :=
  fun _ hx => (hasDerivAt_Rgap hx).continuousAt.continuousWithinAt

lemma continuousOn_Qgap : ContinuousOn Q (Ioi 1) :=
  fun _ hx => (hasDerivAt_Qgap hx).continuousAt.continuousWithinAt

theorem strictAntiOn_Rgap : StrictAntiOn Rgap (Ioi 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 1) continuousOn_Rgap
  intro x hx
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_Rgap hx).deriv]; exact dRgap_neg hx

theorem strictAntiOn_Qgap : StrictAntiOn Q (Ioi 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 1) continuousOn_Qgap
  intro x hx
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_Qgap hx).deriv]; exact dRgap_div_neg hx

end Derivatives

section Limits

lemma tendsto_neg_log_one_sub_inv_sq_atTop :
    Tendsto (fun x : ℝ => -log (1 - (x ^ 2)⁻¹)) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => 1 - (x ^ 2)⁻¹) atTop (𝓝 1) := by
    have := (tendsto_pow_atTop (α := ℝ) (two_ne_zero)).inv_tendsto_atTop
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
  have := ((Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp h).neg
  simpa using this

lemma tendsto_Rgap_atTop : Tendsto Rgap atTop (𝓝 0) := by
  have hb : Tendsto (fun x : ℝ => 2 / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with x hx using (Rgap_pos hx).le
  · filter_upwards [eventually_gt_atTop 2] with x hx
    have h := neg_log_one_sub_inv_sq_le (by linarith : (1 : ℝ) < x)
    unfold Rgap
    have hx2 : 0 < x ^ 2 - 1 := by nlinarith
    calc -x * log (1 - (x ^ 2)⁻¹) = x * -log (1 - (x ^ 2)⁻¹) := by ring
      _ ≤ x * (1 / (x ^ 2 - 1)) := mul_le_mul_of_nonneg_left h (by linarith)
      _ ≤ 2 / x := by
        rw [mul_one_div, div_le_div_iff₀ hx2 (by linarith)]; nlinarith

lemma tendsto_Qgap_atTop : Tendsto Q atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_neg_log_one_sub_inv_sq_atTop ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with x hx using (Qgap_pos hx).le
  · filter_upwards [eventually_gt_atTop 1] with x hx using Qgap_le hx

lemma tendsto_neg_log_one_sub_inv_sq_nhdsGT_one :
    Tendsto (fun x : ℝ => -log (1 - (x ^ 2)⁻¹)) (𝓝[>] 1) atTop := by
  have hc : ContinuousAt (fun x : ℝ => 1 - (x ^ 2)⁻¹) 1 :=
    continuousAt_const.sub (((continuous_pow 2).continuousAt (x := (1 : ℝ))).inv₀
      (pow_ne_zero 2 one_ne_zero))
  have h1 : Tendsto (fun x : ℝ => 1 - (x ^ 2)⁻¹) (𝓝 1) (𝓝 0) := by
    have h := hc.tendsto
    have e : (1 : ℝ) - ((1 : ℝ) ^ 2)⁻¹ = 0 := by norm_num
    rw [e] at h
    exact h
  have h0 : Tendsto (fun x : ℝ => 1 - (x ^ 2)⁻¹) (𝓝[>] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h1.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun x hx => one_sub_inv_sq_pos hx⟩
  exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h0)

lemma tendsto_Rgap_nhdsGT_one : Tendsto Rgap (𝓝[>] 1) atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_neg_log_one_sub_inv_sq_nhdsGT_one
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx : 1 < x := hx
  have := neg_log_one_sub_inv_sq_pos hx
  unfold Rgap; nlinarith

lemma tendsto_Qgap_nhdsGT_one : Tendsto Q (𝓝[>] 1) atTop := by
  have h := tendsto_neg_log_one_sub_inv_sq_nhdsGT_one.atTop_div_const (r := 2) two_pos
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [self_mem_nhdsWithin] with x hx using half_le_Qgap hx

/-- Every positive level is a value of `R` on `(1, ∞)`. -/
theorem exists_Rgap_eq {w : ℝ} (hw : 0 < w) : ∃ y, 1 < y ∧ Rgap y = w := by
  obtain ⟨a, ha1, haw⟩ : ∃ a, 1 < a ∧ w < Rgap a := by
    have h1 := (tendsto_Rgap_nhdsGT_one.eventually (eventually_gt_atTop w))
    obtain ⟨a, ha⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨a, ha.2, ha.1⟩
  obtain ⟨b, hab, hbw⟩ : ∃ b, a ≤ b ∧ Rgap b < w := by
    obtain ⟨b, hb⟩ := ((tendsto_Rgap_atTop.eventually (gt_mem_nhds hw)).and
      (eventually_ge_atTop a)).exists
    exact ⟨b, hb.2, hb.1⟩
  have hc : ContinuousOn Rgap (Icc a b) :=
    continuousOn_Rgap.mono fun t ht => lt_of_lt_of_le ha1 ht.1
  obtain ⟨y, hy, hyw⟩ := intermediate_value_Icc' hab hc ⟨hbw.le, haw.le⟩
  exact ⟨y, lt_of_lt_of_le ha1 hy.1, hyw⟩

end Limits

end MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap
