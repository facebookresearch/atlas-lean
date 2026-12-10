/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.AnonymousPriceHighPriceLimit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-! # Tests for Lemma 10 (anonymous-pricing revenue at high prices)

* The algebraic step on the equal-revenue factors `p/(p + cᵢ)`: with `c = (1, 2)`,
  `p (1 - ∏ᵢ p/(p + cᵢ)) → 1 + 2 = 3`.
* Two buyers with point masses at `1` and `2`: the endpoint values are `0`, so the expected
  receipt tends to `0`.
* Two independent equal-revenue buyers, the laws of `1 - q` and `2 - 2q`: the receipt tends to the
  positive sum `3` of their endpoints and stays strictly below `3` at every finite price.
-/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

namespace MathlibExtTest.GameTheory.MechanismDesign.AnonymousPriceHighPriceLimit

private lemma tendsto_factor {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun p : ℝ => p * (1 - p / (p + c))) atTop (𝓝 c) := by
  have h1 : Tendsto (fun p : ℝ => c / (p + c)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ c tendsto_id)
  have h2 : Tendsto (fun p : ℝ => c * (1 - c / (p + c))) atTop (𝓝 (c * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub h1)
  rw [sub_zero, mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with p hp
  have : p + c ≠ 0 := by linarith
  field_simp
  ring

/-- The equal-revenue factors with masses `1` and `2`: the limit is `1 + 2 = 3`. -/
example : Tendsto (fun p : ℝ => p * (1 - ∏ i : Fin 2, p / (p + ![1, 2] i))) atTop
    (𝓝 (∑ i : Fin 2, ![(1 : ℝ), 2] i)) ∧ ∑ i : Fin 2, ![(1 : ℝ), 2] i = 3 :=
  ⟨tendsto_mul_one_sub_prod (fun (i : Fin 2) (p : ℝ) => p / (p + ![1, 2] i)) ![1, 2]
    fun i => tendsto_factor (by fin_cases i <;> norm_num), by simp [Fin.sum_univ_two]; norm_num⟩

/-! ### Point masses -/

private lemma acceptProb_dirac (c v : ℝ) :
    acceptProb (Measure.dirac c) v = if v ≤ c then 1 else 0 := by
  rw [acceptProb, measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]
  by_cases h : v ≤ c
  · simp [h]
  · simp [h]

private lemma quantilePrice_dirac (c : ℝ) {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    quantilePrice (Measure.dirac c) q = c := by
  have hs : {v | q ≤ acceptProb (Measure.dirac c) v} = Iic c := by
    ext v
    simp only [mem_ofPred_eq, mem_Iic, acceptProb_dirac]
    split_ifs with hv
    · simp [hq.2, hv]
    · simp only [hv, iff_false, not_le]; exact hq.1
  rw [quantilePrice, hs, csSup_Iic]

private lemma isRegular_dirac (c : ℝ) : IsRegular (Measure.dirac c) := by
  have hl : ConcaveOn ℝ (Ioc (0 : ℝ) 1) (fun q : ℝ => c * q) :=
    (LinearMap.mulRight ℝ c).concaveOn (convex_Ioc 0 1) |>.congr fun q _ => by simp [mul_comm]
  refine hl.congr fun q hq => ?_
  change c * q = q * quantilePrice (Measure.dirac c) q
  rw [quantilePrice_dirac c hq, mul_comm]

private lemma limitAtZero_dirac {c : ℝ} (hc : 0 ≤ c) :
    limitAtZero (revenueCurve (Measure.dirac c)) = 0 := by
  refine tendsto_nhds_unique (tendsto_limitAtZero (isRegular_dirac c) fun q hq => ?_) ?_
  · change 0 ≤ q * quantilePrice _ q
    rw [quantilePrice_dirac c hq]; exact mul_nonneg hq.1.le hc
  · have h2 : Tendsto (fun q : ℝ => q * c) (𝓝[>] 0) (𝓝 (0 * c)) :=
      tendsto_nhdsWithin_of_tendsto_nhds ((continuous_id.mul continuous_const).tendsto 0)
    rw [zero_mul] at h2
    refine h2.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with q hq
    change q * c = q * quantilePrice _ q
    rw [quantilePrice_dirac c ⟨hq.1, hq.2.le⟩]

/-- Two point masses at `1` and `2`: the high-price limit is `0 + 0`. -/
example : Tendsto (fun p => ∫ v, anonymousReceipt p v ∂Measure.pi
    (fun i : Fin 2 => Measure.dirac (![(1 : ℝ), 2] i))) atTop (𝓝 0) := by
  have h := tendsto_integral_anonymousReceipt_atTop
    (fun i : Fin 2 => Measure.dirac (![(1 : ℝ), 2] i))
    (fun i => by fin_cases i <;> simp [Measure.dirac_apply']) (fun i => isRegular_dirac _)
  simpa [Fin.sum_univ_two, limitAtZero_dirac] using h

/-! ### Actual laws with nonzero endpoints

The equal-revenue laws of the curves `1 - q` and `2 - 2q`, each a probability law on `[0, ∞)` with
left CDF `p / (p + c)` at `p > 0`. Their endpoint values are `1` and `2`, so the expected receipt
of the common posted price tends to `3`; at every finite price it is strictly below `3`. The
affine-curve computations are adapted from the test of `JQAux.Lemma12Law`.
-/

open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

section Affine

variable {b m : ℝ}

private lemma affine_concave : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => b + m * q) :=
  ⟨convex_Icc 0 1, fun x _ y _ s t _ _ hst => le_of_eq (by
    simp only [smul_eq_mul]
    have : t = 1 - s := by linarith
    subst this; ring)⟩

private lemma affine_cont : ContinuousOn (fun q : ℝ => b + m * q) (Icc 0 1) :=
  (continuous_const.add (continuous_const.mul continuous_id)).continuousOn

private lemma sellQuantile_affine (hb : 0 ≤ b) (v : ℝ) :
    sellQuantile (fun q => b + m * q) v = if v ≤ b + m then 1 else b / (v - m) := by
  split_ifs with hv
  · have hs : sellSet (fun q => b + m * q) v = Icc 0 1 := by
      ext q
      simp only [sellSet, mem_ofPred_eq, mem_Icc]
      constructor
      · exact fun h => h.1
      · intro hq
        refine ⟨hq, ?_⟩
        nlinarith [hq.1, hq.2]
    rw [sellQuantile, hs, csSup_Icc zero_le_one]
  · push Not at hv
    have hvm : 0 < v - m := by linarith
    have hs : sellSet (fun q => b + m * q) v = Icc 0 (b / (v - m)) := by
      ext q
      simp only [sellSet, mem_ofPred_eq, mem_Icc]
      constructor
      · rintro ⟨⟨hq0, _⟩, h⟩
        exact ⟨hq0, by rw [le_div_iff₀ hvm]; linarith⟩
      · rintro ⟨hq0, h⟩
        have hb1 : b / (v - m) ≤ 1 := by rw [div_le_one hvm]; linarith
        have hq1 : q ≤ 1 := h.trans hb1
        rw [le_div_iff₀ hvm] at h
        exact ⟨⟨hq0, hq1⟩, by linarith⟩
    rw [sellQuantile, hs, csSup_Icc (div_nonneg hb hvm.le)]

private lemma acceptProb_affine (hb : 0 ≤ b) (v : ℝ) :
    acceptProb (valueLaw fun q => b + m * q) v = if v ≤ b + m then 1 else b / (v - m) := by
  rw [acceptProb, valueLaw_real_Ici affine_concave affine_cont (by simpa using hb),
    sellQuantile_affine hb]

private lemma real_Iio_affine (hb : 0 ≤ b) (v : ℝ) :
    (valueLaw fun q => b + m * q).real (Iio v) = 1 - if v ≤ b + m then 1 else b / (v - m) := by
  rw [valueLaw_real_Iio affine_concave affine_cont (by simpa using hb), sellQuantile_affine hb]

private lemma support_affine (hb : 0 ≤ b) (hbm : 0 ≤ b + m) :
    (valueLaw fun q => b + m * q) (Iio 0) = 0 := by
  have h := real_Iio_affine (m := m) hb 0
  simp only [hbm, ↓reduceIte, sub_self] at h
  rwa [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top _ _)] at h

private lemma quantilePrice_affine (hb : 0 ≤ b) {q : ℝ}
    (hq : q ∈ Ioc (0 : ℝ) 1) : quantilePrice (valueLaw fun q => b + m * q) q = m + b / q := by
  have hq0 := hq.1
  have hbq : b ≤ b / q := by rw [le_div_iff₀ hq0]; nlinarith [hq.2]
  have hs : {v | q ≤ acceptProb (valueLaw fun q => b + m * q) v} = Iic (m + b / q) := by
    ext v
    simp only [mem_ofPred_eq, mem_Iic, acceptProb_affine hb]
    split_ifs with hv
    · simp only [hq.2, true_iff]; linarith
    · push Not at hv
      have hvm : 0 < v - m := by linarith
      rw [le_div_iff₀ hvm]
      constructor
      · intro h
        rw [le_div_iff₀ hq0] at hbq
        have : v - m ≤ b / q := by rw [le_div_iff₀ hq0]; linarith
        linarith
      · intro h
        have : v - m ≤ b / q := by linarith
        rw [le_div_iff₀ hq0] at this
        linarith
  rw [quantilePrice, hs, csSup_Iic]

private lemma revenueCurve_affine (hb : 0 ≤ b) {q : ℝ}
    (hq : q ∈ Ioc (0 : ℝ) 1) : revenueCurve (valueLaw fun q => b + m * q) q = b + m * q := by
  rw [revenueCurve, quantilePrice_affine hb hq]
  field_simp [hq.1.ne']
  ring

private lemma isRegular_affine (hb : 0 ≤ b) :
    IsRegular (valueLaw fun q => b + m * q) :=
  (affine_concave.subset Ioc_subset_Icc_self (convex_Ioc 0 1)).congr
    fun _ hq => (revenueCurve_affine hb hq).symm

private lemma nonneg_affine (hb : 0 ≤ b) (hbm : 0 ≤ b + m) :
    ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ revenueCurve (valueLaw fun q => b + m * q) x := fun x hx => by
  rw [revenueCurve_affine hb hx]; nlinarith [hx.1, hx.2]

private lemma limitAtZero_affine (hb : 0 ≤ b) (hbm : 0 ≤ b + m) :
    limitAtZero (revenueCurve (valueLaw fun q => b + m * q)) = b := by
  have h1 := tendsto_limitAtZero (isRegular_affine hb) (nonneg_affine hb hbm)
  have h2 : Tendsto (fun q : ℝ => b + m * q) (𝓝[>] 0) (𝓝 b) := by
    have : Tendsto (fun q : ℝ => b + m * q) (𝓝 0) (𝓝 (b + m * 0)) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 0)
    simpa using this.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with q hq
  exact (revenueCurve_affine hb ⟨hq.1, hq.2.le⟩).symm

end Affine

/-- The equal-revenue laws of `1 - q` and `2 - 2q`. -/
private noncomputable abbrev er2 (i : Fin 2) : Measure ℝ :=
  valueLaw fun q => ![(1 : ℝ), 2] i + (-![(1 : ℝ), 2] i) * q

private lemma er2_Iio (i : Fin 2) {p : ℝ} (hp : 0 < p) :
    (er2 i).real (Iio p) = p / (p + ![(1 : ℝ), 2] i) := by
  have hc : 0 < ![(1 : ℝ), 2] i := by fin_cases i <;> norm_num
  change (valueLaw fun q => ![(1 : ℝ), 2] i + (-![(1 : ℝ), 2] i) * q).real (Iio p) = _
  generalize ![(1 : ℝ), 2] i = c at hc ⊢
  rw [real_Iio_affine hc.le, ite_eq_right (by linarith : ¬ p ≤ c + -c), sub_neg_eq_add]
  have : p + c ≠ 0 := by linarith
  rw [eq_div_iff this, sub_mul, div_mul_cancel₀ _ this]
  ring

/-- Lemma 10 on actual independent laws: the expected receipt tends to the positive sum `3`. -/
example : Tendsto (fun p => ∫ v, anonymousReceipt p v ∂Measure.pi er2) atTop (𝓝 3) := by
  have hc : ∀ i : Fin 2, 0 < ![(1 : ℝ), 2] i := fun i => by fin_cases i <;> norm_num
  have h := tendsto_integral_anonymousReceipt_atTop er2
    (fun i => support_affine (hc i).le (by simp))
    (fun i => isRegular_affine (hc i).le)
  have hl : ∑ i : Fin 2, limitAtZero (revenueCurve (er2 i)) = 3 := by
    rw [Fin.sum_univ_two, limitAtZero_affine (hc 0).le (by simp),
      limitAtZero_affine (hc 1).le (by simp)]
    norm_num
  rwa [hl] at h

/-- The sum `3` is approached, not attained: the receipt `p (3p + 2) / ((p + 1)(p + 2))` is
strictly below `3` at every finite price `p > 0`. -/
example (p : ℝ) (hp : 0 < p) : ∫ v, anonymousReceipt p v ∂Measure.pi er2 < 3 := by
  rw [expectedAnonymousRevenue_eq, Fin.prod_univ_two, er2_Iio 0 hp, er2_Iio 1 hp]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : 0 < p + 1 := by linarith
  have h2 : 0 < p + 2 := by linarith
  rw [show p * (1 - p / (p + 1) * (p / (p + 2))) = p * (3 * p + 2) / ((p + 1) * (p + 2)) by
    field_simp; ring]
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

#print axioms tendsto_integral_anonymousReceipt_atTop
#print axioms tendsto_mul_one_sub_prod

end MathlibExtTest.GameTheory.MechanismDesign.AnonymousPriceHighPriceLimit
