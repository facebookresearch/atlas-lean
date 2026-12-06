/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.JinFourReserve

namespace MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.JinFourReserve

open Set MeasureTheory
open scoped ENNReal
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

-- The candidate reserves `v₂` and `v₃` round to the published `1.0000` (for `v₁`, see the
-- four-buyer tests).
example : |∫ b, reserveReceipt (97 / 100) b ∂Measure.pi jinFourLaws - 1| < 5 / 100000 := by
  have h := jinFour_reserveRevenue_v₂_mem
  rw [abs_lt]; constructor <;> linarith [h.1, h.2]

example : |∫ b, reserveReceipt (7231 / 10000) b ∂Measure.pi jinFourLaws - 1| < 5 / 100000 := by
  have h := jinFour_reserveRevenue_v₃_mem
  rw [abs_lt]; constructor <;> linarith [h.1, h.2]

-- Negative controls: the reserve `v₂` earns strictly less than `1`, the reserve `v₃` strictly
-- more, so neither value is the exact decimal `1`.
example : ∫ b, reserveReceipt (97 / 100) b ∂Measure.pi jinFourLaws < 1 := by
  linarith [jinFour_reserveRevenue_v₂_mem.2]

example : 1 < ∫ b, reserveReceipt (7231 / 10000) b ∂Measure.pi jinFourLaws := by
  linarith [jinFour_reserveRevenue_v₃_mem.1]

-- The tail pieces at sample points: between `v₃` and `v₂`, between `v₂` and `v₁`, and above `v₁`
-- (almost surely zero there).
example : Measure.pi jinFourLaws {b | 4 / 5 < secondHighestBid b} =
    ENNReal.ofReal (jinFourLow (4 / 5)) :=
  jinFour_secondTail_low (by norm_num) (by norm_num)

example : Measure.pi jinFourLaws {b | 1 < secondHighestBid b} =
    ENNReal.ofReal (jinFourMid 1) :=
  jinFour_secondTail_mid (by norm_num) (by norm_num)

example : Measure.pi jinFourLaws {b | 2 < secondHighestBid b} = 0 :=
  jinFour_secondTail_high (by norm_num)

-- Endpoints of the tail pieces: at `t = v₂` the middle formula applies (buyer `2` is at most `v₂`,
-- so it does not exceed `t`), and at `t = v₁` the tail is already zero.
example : Measure.pi jinFourLaws {b | 97 / 100 < secondHighestBid b} =
    ENNReal.ofReal (jinFourMid (97 / 100)) :=
  jinFour_secondTail_mid le_rfl (by norm_num)

example : Measure.pi jinFourLaws {b | 1157 / 625 < secondHighestBid b} = 0 :=
  jinFour_secondTail_high le_rfl

-- The partial fractions agree with the product form at a sample point.
example : jinFourLow 1 = ((1 * (1688063 / 2213125) + 1 * (297693 / 193100) +
    1688063 / 2213125 * (297693 / 193100)) * 1 + 1 * (1688063 / 2213125) * (297693 / 193100)) /
      ((1 + 1) * (1 + 1688063 / 2213125) * (1 + 297693 / 193100)) :=
  jinFourLow_eq one_pos

-- The tail between `v₂` and `v₁` at `t = 1` is the rational `r₁ / (2 (1 + r₁))`, not `1 / 2`.
example : jinFourMid 1 = 1688063 / 7802376 := by norm_num [jinFourMid]

example : jinFourMid 1 ≠ 1 / 2 := by norm_num [jinFourMid]

-- Actual reserve revenue against the benchmark: the reserve `v₃` earns at most the anonymous
-- reserve benchmark through the landed lower bound (a weak inequality; it needs `0 ≤ r` but no
-- almost sure hypothesis), and the benchmark is strictly above `1`, so it is not at most `1`.
example : ENNReal.ofReal (∫ b, reserveReceipt (7231 / 10000) b ∂Measure.pi jinFourLaws) ≤
    anonymousReserveBenchmark jinFourLaws :=
  ofReal_integral_reserveReceipt_le_benchmark jinFourLaws (by norm_num)

example : ENNReal.ofReal 1 < anonymousReserveBenchmark jinFourLaws :=
  lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨by norm_num, by norm_num⟩)
    jinFour_one_lt_reserveBenchmark.1

example : ¬ anonymousReserveBenchmark jinFourLaws ≤ ENNReal.ofReal 1 := by
  intro h
  have h1 := jinFour_one_lt_reserveBenchmark.1.trans h
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h1
  norm_num at h1

/-! ## Where the tail formulas hold -/

private theorem second_expand (g : Fin 4 → ℝ) :
    ∏ i, g i + ∑ i, (1 - g i) * ∏ j ∈ Finset.univ.erase i, g j =
      g 0 * g 1 * g 2 * g 3 + (1 - g 0) * (g 1 * g 2 * g 3) + (1 - g 1) * (g 0 * g 2 * g 3) +
        (1 - g 2) * (g 0 * g 1 * g 3) + (1 - g 3) * (g 0 * g 1 * g 2) := by
  have e0 : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
  have e1 : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
  have e2 : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
  have e3 : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
  rw [Fin.prod_univ_four, Fin.sum_univ_four, e0, e1, e2, e3]
  simp only [Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({3} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
    Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4))),
    Finset.prod_singleton]
  ring

/-- The actual tail at `t = 1/2`, below `v₃`: the last buyer, of value `v₃ > 1/2`, always exceeds
`t`, so the second-highest value exceeds `t` exactly when one of buyers `0`, `1`, `2` does. -/
private theorem secondTail_half :
    Measure.pi jinFourLaws {b | (1 / 2 : ℝ) < secondHighestBid b} =
      ENNReal.ofReal (1 - 1 / 2 / (1 / 2 + 1) * (1 / 2 / (1 / 2 + 1688063 / 2213125)) *
        (1 / 2 / (1 / 2 + 297693 / 193100))) := by
  have g0 : (jinFourLaws 0 (Iic (1 / 2 : ℝ))).toReal = 1 / 2 / (1 / 2 + 1) := by
    change triangularInfLaw.real (Iic _) = _
    exact triangularInfLaw_real_Iic (by norm_num)
  have g1 : (jinFourLaws 1 (Iic (1 / 2 : ℝ))).toReal = 1 / 2 / (1 / 2 + 1688063 / 2213125) := by
    change (triLaw jinFourθ₁).real (Iic _) = _
    rw [triLaw_real_Iic_eq _ (by norm_num), ite_eq_right (by simp only [jinFourθ₁]; norm_num)]
    rfl
  have g2 : (jinFourLaws 2 (Iic (1 / 2 : ℝ))).toReal = 1 / 2 / (1 / 2 + 297693 / 193100) := by
    change (triLaw jinFourθ₂).real (Iic _) = _
    rw [triLaw_real_Iic_eq _ (by norm_num), ite_eq_right (by simp only [jinFourθ₂]; norm_num)]
    rfl
  have g3 : (jinFourLaws 3 (Iic (1 / 2 : ℝ))).toReal = 0 := by
    change (Measure.dirac (7231 / 10000 : ℝ)).real (Iic _) = _
    simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
    norm_num
  rw [pi_lt_secondHighestBid_eq jinFourLaws (by norm_num),
    second_expand fun i => (jinFourLaws i (Iic (1 / 2 : ℝ))).toReal, g0, g1, g2, g3]
  congr 1
  ring

-- Below `v₃` the low formula is not the tail: at `t = 1/2` the tail is
-- `1 - F₀ F₁ F₂ ≈ 0.968`, while `jinFourLow (1/2) ≈ 0.754` counts two of buyers `0`, `1`, `2`.
example : Measure.pi jinFourLaws {b | (1 / 2 : ℝ) < secondHighestBid b} ≠
    ENNReal.ofReal (jinFourLow (1 / 2)) := by
  rw [secondTail_half, Ne, ENNReal.ofReal_eq_ofReal_iff (by norm_num)
    (jinFourLow_pos (by norm_num)).le, jinFourLow_eq (by norm_num)]
  norm_num

-- At `t = v₂` the low formula is not the tail either: the tail there is `jinFourMid v₂`
-- (`jinFour_secondTail_mid` includes `t = v₂`), and `jinFourLow v₂ ≠ jinFourMid v₂`.
example : Measure.pi jinFourLaws {b | (97 / 100 : ℝ) < secondHighestBid b} ≠
    ENNReal.ofReal (jinFourLow (97 / 100)) := by
  rw [jinFour_secondTail_mid le_rfl (by norm_num), Ne, ENNReal.ofReal_eq_ofReal_iff
    (jinFourMid_pos (by norm_num)).le (jinFourLow_pos (by norm_num)).le,
    jinFourLow_eq (by norm_num)]
  norm_num [jinFourMid]

-- At `t = v₁` the middle formula is not the tail: the tail is `0`, the formula is positive.
example : Measure.pi jinFourLaws {b | (1157 / 625 : ℝ) < secondHighestBid b} = 0 ∧
    ENNReal.ofReal (jinFourMid (1157 / 625)) ≠ 0 := by
  refine ⟨jinFour_secondTail_high le_rfl, ?_⟩
  rw [Ne, ENNReal.ofReal_eq_zero, not_le]
  exact jinFourMid_pos (by norm_num)

/-! ## The formulas at a pole -/

-- A quotient with denominator zero is zero: the middle formula is `0` at `t = -1`, unlike its
-- positive values for `t > 0`.
example : jinFourMid (-1) = 0 := by norm_num [jinFourMid]

example : ¬ 0 < jinFourMid (-1) := by norm_num [jinFourMid]

-- The low formula drops only the summand with zero denominator at `t = -1`: the value is
-- `A₁ / (r₁ - 1) + A₂ / (r₂ - 1)`, not `0`.
example : jinFourLow (-1) =
    -1398542477521541417 / 174775736790655150 / (-1 + 1688063 / 2213125) +
      -345727658664331812 / 34815542999007725 / (-1 + 297693 / 193100) := by
  norm_num [jinFourLow]

example : jinFourLow (-1) ≠ 0 := by norm_num [jinFourLow]

/-! ## Inclusive and strict sale at the reserve `v₃` -/

-- The last buyer's value is exactly `v₃`, so the reserve `v₃` sells with probability `1` when a
-- tie buys (the term `r P(H ≥ r)` of the proof of Lemma 7) ...
example : Measure.pi jinFourLaws {b | (7231 / 10000 : ℝ) ≤ highestBid b} = 1 := by
  rw [pi_le_highestBid_eq_ofReal jinFourLaws (by norm_num), Fin.prod_univ_four]
  have c3 : (jinFourLaws 3).real (Iio (7231 / 10000)) = 0 := by
    change (Measure.dirac (7231 / 10000 : ℝ)).real (Iio _) = _
    simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Iio]
  rw [c3, mul_zero, sub_zero, ENNReal.ofReal_one]

-- ... but the highest value exceeds `v₃` strictly (the printed term `r (1 - D₁(r))`) with
-- probability `1 - F₀ F₁ F₂ < 1`, since buyers `0`, `1`, `2` can all be at most `v₃`.
example : Measure.pi jinFourLaws {b | (7231 / 10000 : ℝ) < highestBid b} < 1 := by
  have hset : {b : Fin 4 → ℝ | (7231 / 10000 : ℝ) < highestBid b} =
      (Set.pi univ fun _ => Iic (7231 / 10000 : ℝ))ᶜ := by
    ext b
    simp only [mem_ofPred_eq, mem_compl_iff, mem_pi, mem_univ, true_implies, mem_Iic, not_forall,
      not_le]
    exact MathlibExt.Probability.OrderStatistics.lt_highestBid_iff (by norm_num)
  rw [hset, prob_compl_eq_one_sub (MeasurableSet.univ_pi fun _ => measurableSet_Iic),
    Measure.pi_pi]
  refine ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero ?_
  rw [Fin.prod_univ_four]
  have h0 : (jinFourLaws 0 (Iic (7231 / 10000 : ℝ))).toReal =
      7231 / 10000 / (7231 / 10000 + 1) := by
    change triangularInfLaw.real (Iic _) = _
    exact triangularInfLaw_real_Iic (by norm_num)
  have h1 : (jinFourLaws 1 (Iic (7231 / 10000 : ℝ))).toReal =
      7231 / 10000 / (7231 / 10000 + 1688063 / 2213125) := by
    change (triLaw jinFourθ₁).real (Iic _) = _
    rw [triLaw_real_Iic_eq _ (by norm_num), ite_eq_right (by simp only [jinFourθ₁]; norm_num)]
    rfl
  have h2 : (jinFourLaws 2 (Iic (7231 / 10000 : ℝ))).toReal =
      7231 / 10000 / (7231 / 10000 + 297693 / 193100) := by
    change (triLaw jinFourθ₂).real (Iic _) = _
    rw [triLaw_real_Iic_eq _ (by norm_num), ite_eq_right (by simp only [jinFourθ₂]; norm_num)]
    rfl
  have ne : ∀ {x : ℝ≥0∞} {y : ℝ}, x.toReal = y → y ≠ 0 → x ≠ 0 := fun hx hy h => by
    rw [h, ENNReal.toReal_zero] at hx; exact hy hx.symm
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (ne h0 (by norm_num)) (ne h1 (by norm_num)))
    (ne h2 (by norm_num))) ?_
  change (Measure.dirac (7231 / 10000 : ℝ)) (Iic _) ≠ 0
  simp [Measure.dirac_apply' _ measurableSet_Iic]

/-! ## Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.jinFour_reserveRevenue_v₃_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jinFour_reserveRevenue_v₃_mem

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.jinFour_reserveRevenue_v₂_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jinFour_reserveRevenue_v₂_mem

end MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.JinFourReserve
