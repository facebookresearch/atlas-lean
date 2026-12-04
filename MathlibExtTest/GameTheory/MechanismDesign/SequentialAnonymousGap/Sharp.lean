/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap

/-!
# The lower-bound family and the supremum: client checks

End to end: concrete regular laws, a two-point law that is not regular, the explicit finite
families, the supremum `isLUB_sequentialAnonymousRatios`, and the identification of the
triangular laws with the library's.
-/

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap

namespace MathlibExtTest.SequentialAnonymousGap.Sharp

/-! ### Boundary conventions -/

-- Buying at equality: `TRI(v, q)` refuses its own monopoly price with probability `1 - q`.
example : triRefuse 4 (1 / 4) 4 = 3 / 4 := by
  rw [triRefuse_self (by norm_num)]; norm_num

-- Above the cap every buyer refuses; at nonpositive prices nobody refuses.
example : triRefuse 4 (1 / 4) 5 = 1 := triRefuse_of_lt (by norm_num) (by norm_num)
example : triRefuse 4 (1 / 4) 0 = 0 := by simp [triRefuse]

-- The deterministic value `1` accepts the price `1`.
example : refuseProb (Measure.dirac (1 : ℝ)) 1 = 0 := by
  rw [refuseProb, measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]
  simp [Set.indicator]

-- A sequential mechanism: price 2 accepted w.p. 1/2, then price 1 accepted surely.
example : seqRevenueList [(2, 1 / 2), (1, 1)] = 3 / 2 := by
  norm_num [seqRevenueList]

-- Visiting the higher value first is never worse (exchange step).
example : seqRevenueList [(1, 1 / 2), (3, 1 / 2)] ≤ seqRevenueList [(3, 1 / 2), (1, 1 / 2)] :=
  seqRevenueList_swap (by norm_num) (by norm_num) (by norm_num) []

/-! ### Concrete laws -/

example : acceptProb equalRevenueLaw 3 = 1 / 4 := by
  rw [acceptProb_equalRevenueLaw (by norm_num)]; norm_num

example : refuseProb (triLaw 4 (1 / 4)) 2 = 3 / 5 := by
  rw [refuseProb_triLaw (by norm_num) (by norm_num) (by norm_num),
    triRefuse_of_le (by norm_num) (by norm_num)]
  norm_num

example : IsRegularLaw (triLaw 4 (1 / 4)) := isRegularLaw_triLaw (by norm_num) (by norm_num)
  (by norm_num)

example : IsRegularLaw equalRevenueLaw := isRegularLaw_equalRevenueLaw

/-! ### Regularity is a real restriction: a two-point law is not regular -/

/-- Values `1` and `10` with probability one half each. -/
noncomputable def twoPoint : Measure ℝ := (2 : ENNReal)⁻¹ • (Measure.dirac 1 + Measure.dirac 10)

lemma twoPoint_accept (x : ℝ) :
    acceptProb twoPoint x = (if x ≤ 1 then 1 / 2 else 0) + (if x ≤ 10 then 1 / 2 else 0) := by
  unfold acceptProb twoPoint
  rw [measureReal_def, smul_apply, add_apply,
    Measure.dirac_apply' _ measurableSet_Ici, Measure.dirac_apply' _ measurableSet_Ici]
  simp only [Set.indicator, mem_Ici, Pi.one_apply, smul_eq_mul]
  split_ifs <;> norm_num [ENNReal.toReal_inv]

lemma twoPoint_quantile {u m : ℝ} (h : {x | u ≤ acceptProb twoPoint x} = Iic m) :
    quantilePrice twoPoint u = m := quantilePrice_eq_of_set_eq h

example : ¬ IsRegularLaw twoPoint := by
  intro h
  have hset : ∀ u : ℝ, 1 / 2 < u → u ≤ 1 → {x | u ≤ acceptProb twoPoint x} = Iic 1 := by
    intro u hu1 hu2
    ext x
    simp only [mem_ofPred_eq, mem_Iic, twoPoint_accept]
    constructor
    · intro hx; by_contra hx1; push Not at hx1
      rw [ite_eq_right (by linarith)] at hx; split_ifs at hx <;> linarith
    · intro hx; rw [ite_eq_left hx, ite_eq_left (by linarith)]; linarith
  have hhalf : {x | (1 / 2 : ℝ) ≤ acceptProb twoPoint x} = Iic 10 := by
    ext x
    simp only [mem_ofPred_eq, mem_Iic, twoPoint_accept]
    constructor
    · intro hx; by_contra hx1; push Not at hx1
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith)] at hx; linarith
    · intro hx; rw [ite_eq_left hx]; split_ifs <;> linarith
  have r1 : revenueCurve twoPoint 1 = 1 := by
    simp [revenueCurve, twoPoint_quantile (hset 1 (by norm_num) le_rfl)]
  have r6 : revenueCurve twoPoint (3 / 5) = 3 / 5 := by
    simp [revenueCurve, twoPoint_quantile (hset (3 / 5) (by norm_num) (by norm_num))]
  have r5 : revenueCurve twoPoint (1 / 2) = 5 := by
    rw [revenueCurve, twoPoint_quantile hhalf]; norm_num
  have hc := h.concave.2 (show (1 / 2 : ℝ) ∈ Ioc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Ioc 0 1 by norm_num) (show (0 : ℝ) ≤ 4 / 5 by norm_num)
    (show (0 : ℝ) ≤ 1 / 5 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hc
  rw [show (4 / 5 : ℝ) * (1 / 2) + 1 / 5 * 1 = 3 / 5 by norm_num, r5, r1, r6] at hc
  norm_num at hc

/-! ### Headline results -/

-- Upper bound applied to a concrete two-buyer environment with `AP ≤ 4`.
example (hAP : ∀ x, 0 ≤ x → anonymousRevenue
      (fun b : Bool => if b then triLaw 4 (1 / 4) else equalRevenueLaw) x ≤ 4) :
    seqRevenue (fun b : Bool => if b then triLaw 4 (1 / 4) else equalRevenueLaw) [true, false]
      (fun b => if b then 4 else 10) ≤ cStar * 4 := by
  refine seqRevenue_le_sharpConstant_mul (fun b => ?_) (by simp) (fun b => ?_) (by norm_num) hAP
  · cases b
    · exact isRegularLaw_equalRevenueLaw
    · exact isRegularLaw_triLaw (by norm_num) (by norm_num) (by norm_num)
  · cases b <;> norm_num

example : IsLUB sequentialAnonymousRatios cStar := isLUB_sequentialAnonymousRatios

example : 2 ≤ cStar := two_le_sharpConstant

-- The supremum is approached by finite families; each pays the equal-revenue buyer a finite
-- price.
example : ∀ ε > 0, ∃ l : List (ℝ × ℝ), (∀ a ∈ l, 0 < a.1 ∧ 0 < a.2 ∧ a.2 < 1) ∧
    (∀ x, 0 ≤ x → x * (1 - x / (x + 1) * triProd l x) ≤ 1) ∧
    cStar - ε ≤ 1 + seqRevenueList l :=
  fun _ hε => exists_equalRevenue_triangular_family hε

-- The quantile construction of the triangular law is the `TriangularValueLaw` law; the
-- auxiliary formula outside `0 < q < 1` is the point mass at `0` here.
example : triLaw 4 (1 / 4) = SingleItemPricing.triLaw
    (triParam (v := 4) (q := 1 / 4) (by norm_num) (by norm_num) (by norm_num)) :=
  triLaw_eq_library _ _ _
example : triLaw 4 1 = Measure.dirac 0 := by rw [triLaw_q_one]; norm_num
example : triLaw 4 0 = Measure.dirac 0 := by rw [triLaw_q_zero]; norm_num

-- The finite grid of Lemma 6 with every constraint it carries: valid triangular parameters,
-- the anonymous constraint at every price above `1`, and the excess revenue estimate; and the
-- resulting regular family has anonymous revenue `1` at the price `1`.
example : ∃ l : List (ℝ × ℝ), (∀ a ∈ l, 0 < a.1 ∧ 0 < a.2 ∧ a.2 < 1) ∧
    (∀ x, 1 < x → 1 - (x ^ 2)⁻¹ ≤ triProd l x) ∧
    (∫ t in Ioi 1, integrand t) - 1 / 10 ≤ excess l :=
  exists_grid (by norm_num)

example : ∀ l : List (ℝ × ℝ), (∀ a ∈ l, 0 < a.1 ∧ 0 < a.2 ∧ a.2 < 1) →
    anonymousRevenue (familyLaw l) 1 = 1 :=
  fun _ hl => familyAP_one hl

end MathlibExtTest.SequentialAnonymousGap.Sharp
