/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousPostedPrice
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common posted price with two independent uniform buyers

The probability law is the product of two restrictions of Lebesgue measure to `[0,1]`.
The expected receipt comes from the fixed-price sale rule, not a definition by polynomial.
For prices in `[0,1]`, the loss relative to the maximizing offer factors as a positive
linear factor times a square. Above the support the receipt is almost surely zero.

Source: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, “Optimal auctions vs. anonymous
pricing”, *Games and Economic Behavior* 118 (2019), §2; here specialized to uniform buyers.
-/

@[expose] public section

open MeasureTheory Set

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

private theorem isProbabilityMeasure_unitUniform :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := by
  constructor
  simp [Real.volume_Icc]

/-- For two independent `U[0,1]` buyers, the expected revenue of the common posted price
`p ∈ [0,1]` is `p * (1 - p ^ 2)`. -/
theorem uniformTwo_anonymousRevenue {p : ℝ} (hp : p ∈ Icc 0 1) :
    (∫ v, anonymousReceipt p v ∂Measure.pi
      (fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1))) = p * (1 - p ^ 2) := by
  let inst := isProbabilityMeasure_unitUniform
  rw [expectedAnonymousRevenue_eq]
  have he : Iio p ∩ Icc 0 1 = Ico 0 p := by
    ext t
    constructor
    · exact fun h => ⟨h.2.1, h.1⟩
    · exact fun h => ⟨h.2, h.1, h.2.le.trans hp.2⟩
  simp [measureReal_restrict_apply measurableSet_Iio, he, Real.volume_real_Ico_of_le hp.1]

/-- For two independent `U[0,1]` buyers, a common posted price `p > 1`, above the support of the
values, has expected revenue `0`. -/
theorem uniformTwo_anonymousRevenue_of_one_lt {p : ℝ} (hp : 1 < p) :
    (∫ v, anonymousReceipt p v ∂Measure.pi
      (fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1))) = 0 := by
  let inst := isProbabilityMeasure_unitUniform
  have he : Iio p ∩ Icc 0 1 = Icc 0 1 := inter_eq_right.mpr (by
    intro x hx; exact hx.2.trans_lt hp)
  have hmass : (volume.restrict (Icc (0 : ℝ) 1)).real (Iio p) = 1 := by
    rw [measureReal_restrict_apply measurableSet_Iio, he, Real.volume_real_Icc]
    norm_num
  rw [expectedAnonymousRevenue_eq]
  simp [hmass]

/-- For two independent `U[0,1]` buyers, the common posted price `1 / √3` has expected revenue
`2 / (3 * √3)`. -/
theorem uniformTwo_anonymousRevenue_at_optimal_price :
    (∫ v, anonymousReceipt (1 / √3) v ∂Measure.pi
      (fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1))) = 2 / (3 * √3) := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [uniformTwo_anonymousRevenue ⟨by positivity, (div_le_iff₀ hs).2 (by nlinarith)⟩]
  field_simp
  nlinarith

/-- For two independent `U[0,1]` buyers, the greatest expected revenue over nonnegative common
posted prices is `2 / (3 * √3)`; `uniformTwo_anonymousRevenue_at_optimal_price` shows that the
price `1 / √3` attains it. -/
theorem uniformTwo_anonymousRevenue_isGreatest :
    IsGreatest ((fun p : ℝ => ∫ v, anonymousReceipt p v ∂Measure.pi
      (fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1))) '' Ici 0) (2 / (3 * √3)) := by
  let t : ℝ := 1 / √3
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht2 : 3 * t ^ 2 = 1 := by dsimp [t]; field_simp; nlinarith
  have ht1 : t ≤ 1 := by nlinarith [sq_nonneg (t - 1)]
  have hv : t * (1 - t ^ 2) = 2 / (3 * √3) := by
    have h : t * (1 - t ^ 2) = (2 / 3 : ℝ) * t := by nlinarith [congrArg (t * ·) ht2]
    rw [h]; dsimp [t]; ring
  refine ⟨⟨t, ht.le, (uniformTwo_anonymousRevenue ⟨ht.le, ht1⟩).trans hv⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  dsimp only
  change 0 ≤ p at hp
  by_cases hle : p ≤ 1
  · rw [uniformTwo_anonymousRevenue ⟨hp, hle⟩, ← hv]
    nlinarith [mul_nonneg (sq_nonneg (p - t)) (show 0 ≤ p + 2*t by linarith),
      congrArg ((p - t) * ·) ht2]
  · rw [uniformTwo_anonymousRevenue_of_one_lt (lt_of_not_ge hle)]
    positivity

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
