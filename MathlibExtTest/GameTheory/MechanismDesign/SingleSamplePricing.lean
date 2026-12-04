/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SingleSamplePricing
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

open MeasureTheory Set MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-! Tests for single-sample pricing. -/

/-! ### A point mass: ties sell, and the sample price is optimal -/

/-- At a point mass the sample equals the value; the tie sells, so the receipt is `c`. -/
example (c : ℝ) :
    ∫ x, anonymousReceipt x.1 (fun _ : Unit => x.2) ∂(Measure.dirac c).prod (Measure.dirac c) =
      c := by
  rw [Measure.dirac_prod_dirac, integral_dirac, anonymousReceipt_unit]
  simp

/-- A fixed price above a point mass earns nothing. -/
example : ∫ v, anonymousReceipt (1 : ℝ) (fun _ : Unit => v) ∂Measure.dirac (1 / 2) = 0 := by
  rw [integral_anonymousReceipt_dirac]
  norm_num

/-! ### The uniform law on `[0, 1]` -/

private theorem acceptProb_unif {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    acceptProb (volume.restrict (Icc (0 : ℝ) 1)) v = 1 - v := by
  have : Ici v ∩ Icc (0 : ℝ) 1 = Icc v 1 := by
    ext x
    simp only [mem_inter_iff, mem_Ici, mem_Icc]
    constructor
    · rintro ⟨h1, -, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, hv0.trans h1, h2⟩
  rw [acceptProb, measureReal_restrict_apply measurableSet_Ici, this,
    Real.volume_real_Icc_of_le hv1]

private theorem acceptProb_unif_of_nonpos {v : ℝ} (hv : v ≤ 0) :
    acceptProb (volume.restrict (Icc (0 : ℝ) 1)) v = 1 := by
  rw [acceptProb, measureReal_restrict_apply measurableSet_Ici,
    inter_eq_right.2 fun x (hx : x ∈ Icc (0 : ℝ) 1) => show x ∈ Ici v from hv.trans hx.1,
    Real.volume_real_Icc_of_le zero_le_one]
  norm_num

private theorem acceptProb_unif_of_one_lt {v : ℝ} (hv : 1 < v) :
    acceptProb (volume.restrict (Icc (0 : ℝ) 1)) v = 0 := by
  rw [acceptProb, measureReal_restrict_apply measurableSet_Ici]
  have : Ici v ∩ Icc (0 : ℝ) 1 = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_Ici, mem_Icc, mem_empty_iff_false, iff_false, not_and]
    intro h1 _ h2
    linarith
  simp [this]

private instance : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Icc]⟩

private theorem quantilePrice_unif {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    quantilePrice (volume.restrict (Icc (0 : ℝ) 1)) q = 1 - q := by
  have : {v | q ≤ acceptProb (volume.restrict (Icc (0 : ℝ) 1)) v} = Iic (1 - q) := by
    ext v
    simp only [mem_ofPred_eq, mem_Iic]
    rcases le_or_gt v 0 with h0 | h0
    · rw [acceptProb_unif_of_nonpos h0]
      constructor <;> intro <;> linarith [hq.2]
    rcases le_or_gt v 1 with h1 | h1
    · rw [acceptProb_unif h0.le h1]
      constructor <;> intro <;> linarith
    · rw [acceptProb_unif_of_one_lt h1]
      constructor <;> intro <;> linarith [hq.1]
  rw [quantilePrice, this, csSup_Iic]

/-- The uniform law is regular: its revenue curve is `q * (1 - q)`. -/
theorem isRegular_unif : IsRegular (volume.restrict (Icc (0 : ℝ) 1)) := by
  refine ⟨convex_Ioc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have hxy : a • x + b • y ∈ Ioc (0 : ℝ) 1 := convex_Ioc 0 1 hx hy ha hb hab
  simp only [smul_eq_mul] at hxy ⊢
  simp only [revenueCurve, quantilePrice_unif hx, quantilePrice_unif hy, quantilePrice_unif hxy]
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_nonneg ha hb, sq_nonneg (x - y)]

private theorem h0_unif : volume.restrict (Icc (0 : ℝ) 1) (Iio 0) = 0 := by
  rw [Measure.restrict_apply measurableSet_Iio]
  have : Iio (0 : ℝ) ∩ Icc 0 1 = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    linarith
  simp [this]

/-- For two uniform draws the sample price earns `1 / 6`, the area under `q * (1 - q)`. -/
theorem singleSample_unif :
    ∫ x, anonymousReceipt x.1 (fun _ : Unit => x.2) ∂(volume.restrict (Icc (0 : ℝ) 1)).prod
      (volume.restrict (Icc (0 : ℝ) 1)) = 1 / 6 := by
  rw [integral_anonymousReceipt_pair h0_unif isRegular_unif,
    setIntegral_congr_fun measurableSet_Icc (g := fun s => s - s ^ 2) (fun s hs => by
      simp only
      rw [acceptProb_unif hs.1 hs.2]
      ring),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
      ((continuous_pow 2).intervalIntegrable _ _), integral_id, integral_pow]
  norm_num

/-- The bound is not tight here: `1 / 6` against half the monopoly revenue `1 / 8`; and the sample
price is not optimal, `1 / 6 < 1 / 4`. -/
example : 1 / 2 * ∫ v, anonymousReceipt (1 / 2 : ℝ) (fun _ : Unit => v)
      ∂volume.restrict (Icc (0 : ℝ) 1) = 1 / 8 ∧
    (1 / 6 : ℝ) < ∫ v, anonymousReceipt (1 / 2 : ℝ) (fun _ : Unit => v)
      ∂volume.restrict (Icc (0 : ℝ) 1) := by
  rw [integral_anonymousReceipt_unit, acceptProb_unif (by norm_num) (by norm_num)]
  norm_num

/-- The theorem applied to the uniform law at the monopoly price `1 / 2`. -/
example : 1 / 2 * ∫ v, anonymousReceipt (1 / 2 : ℝ) (fun _ : Unit => v)
      ∂volume.restrict (Icc (0 : ℝ) 1) ≤
    ∫ x, anonymousReceipt x.1 (fun _ : Unit => x.2) ∂(volume.restrict (Icc (0 : ℝ) 1)).prod
      (volume.restrict (Icc (0 : ℝ) 1)) :=
  half_le_singleSampleRevenue h0_unif isRegular_unif _

/-! ### Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.half_le_singleSampleRevenue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms half_le_singleSampleRevenue

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.half_sSup_le_singleSampleRevenue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms half_sSup_le_singleSampleRevenue

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.not_exists_fixedPrice_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_exists_fixedPrice_half

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.map_quantilePrice_restrict_Ioc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms map_quantilePrice_restrict_Ioc
