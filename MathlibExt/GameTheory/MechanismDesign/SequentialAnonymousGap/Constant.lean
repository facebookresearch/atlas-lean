/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic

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
  (dilog Q cStar integrand)

/-- `R(x) = -x log(1 - x⁻²)`. -/
noncomputable def Rgap (x : ℝ) : ℝ := -x * log (1 - (x ^ 2)⁻¹)

/-- The derivative of `R`. -/
noncomputable def dRgap (x : ℝ) : ℝ := -log (1 - (x ^ 2)⁻¹) - 2 / (x ^ 2 - 1)

section Series

lemma summable_dilog_terms {z : ℝ} (hz : |z| < 1) :
    Summable fun k : ℕ => z ^ (k + 1) / ((k : ℝ) + 1) ^ 2 := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => |z| ^ k)
    (summable_geometric_of_lt_one (abs_nonneg z) hz) (fun k => ?_)
  rw [Real.norm_eq_abs, abs_div, abs_pow, pow_succ]
  have h1 : 1 ≤ |((k : ℝ) + 1) ^ 2| := by
    rw [abs_of_pos (by positivity)]; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  rw [div_le_iff₀ (by linarith)]
  have : |z| ^ k * |z| ≤ |z| ^ k := by
    have := pow_nonneg (abs_nonneg z) k
    nlinarith [abs_nonneg z]
  nlinarith [pow_nonneg (abs_nonneg z) k]

lemma hasSum_log_div {z : ℝ} (hz : |z| < 1) (hz0 : z ≠ 0) :
    HasSum (fun k : ℕ => z ^ k / ((k : ℝ) + 1)) (-log (1 - z) / z) := by
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one hz).div_const z
  convert h using 1
  funext k
  rw [pow_succ]; field_simp

lemma hasDerivAt_dilog {z : ℝ} (hz : |z| < 1) :
    HasDerivAt dilog (∑' k : ℕ, z ^ k / ((k : ℝ) + 1)) z := by
  set r := (1 + |z|) / 2 with hr
  have hr1 : r < 1 := by rw [hr]; linarith
  have hzr : |z| < r := by rw [hr]; linarith
  have hr0' : 0 < r := by rw [hr]; positivity
  have hr0 : 0 ≤ r := hr0'.le
  have hmem : z ∈ Ioo (-r) r := ⟨by linarith [neg_abs_le z], lt_of_le_of_lt (le_abs_self z) hzr⟩
  refine hasDerivAt_tsum_of_isPreconnected (u := fun k : ℕ => r ^ k)
    (g' := fun k y => y ^ k / ((k : ℝ) + 1))
    (summable_geometric_of_lt_one hr0 hr1) isOpen_Ioo isPreconnected_Ioo ?_ ?_
    (y₀ := 0) ⟨by linarith, hr0'⟩ ?_ hmem
  · intro k y _
    have := (hasDerivAt_pow (k + 1) y).div_const (((k : ℝ) + 1) ^ 2)
    convert this using 1
    push_cast
    field_simp
  · intro k y hy
    rw [Real.norm_eq_abs, abs_div, abs_pow]
    have hy' : |y| ≤ r := abs_le.2 ⟨hy.1.le, hy.2.le⟩
    have h1 : (1 : ℝ) ≤ |(k : ℝ) + 1| := by
      rw [abs_of_pos (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    rw [div_le_iff₀ (by linarith)]
    have := pow_le_pow_left₀ (abs_nonneg y) hy' k
    nlinarith [pow_nonneg hr0 k]
  · simp

lemma dilog_nonneg {z : ℝ} (hz0 : 0 ≤ z) : 0 ≤ dilog z :=
  tsum_nonneg fun k => by positivity

lemma dilog_le_neg_log {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) : dilog z ≤ -log (1 - z) := by
  have hz : |z| < 1 := by rwa [abs_of_nonneg hz0]
  rw [← (Real.hasSum_pow_div_log_of_abs_lt_one hz).tsum_eq]
  refine Summable.tsum_le_tsum (fun k => ?_) (summable_dilog_terms hz)
    (Real.hasSum_pow_div_log_of_abs_lt_one hz).summable
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  apply div_le_div_of_nonneg_left (pow_nonneg hz0 _) (by linarith)
  nlinarith

end Series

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

lemma Qgap_le {x : ℝ} (hx : 1 < x) : Q x ≤ -log (1 - (x ^ 2)⁻¹) := by
  unfold Q
  linarith [dilog_nonneg (inv_sq_pos hx).le]

lemma half_le_Qgap {x : ℝ} (hx : 1 < x) : -log (1 - (x ^ 2)⁻¹) / 2 ≤ Q x := by
  unfold Q
  linarith [dilog_le_neg_log (inv_sq_pos hx).le (inv_sq_lt_one hx)]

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
  have hu := inv_sq_pos hx
  have hu1 := inv_sq_lt_one hx
  have habs : |(x ^ 2)⁻¹| < 1 := by rwa [abs_of_pos hu]
  have hd := (hasDerivAt_dilog habs).comp x (hasDerivAt_inv_sq (by linarith : x ≠ 0))
  rw [(hasSum_log_div habs hu.ne').tsum_eq] at hd
  have h := ((hasDerivAt_log_one_sub_inv_sq hx).neg).sub (hd.div_const 2)
  unfold Q dRgap
  convert h using 1
  · funext y; simp only [Pi.sub_apply, Pi.neg_apply, Function.comp_apply]
  have hx0 : x ≠ 0 := by linarith
  have hx2 : x ^ 2 - 1 ≠ 0 := by nlinarith
  have hs : 1 - (x ^ 2)⁻¹ = (x ^ 2 - 1) / x ^ 2 := by field_simp
  generalize log (1 - (x ^ 2)⁻¹) = L
  rw [hs]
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
