/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LaurentSeriesCloseApproximations

namespace MetaMathlibExt

open HahnSeries

variable {K : Type*} [Field K]

private theorem polyPart_eq_zero_of_order_one (α : LaurentSeries K) (ho : α.order = 1) :
    laurentPolyPart α = 0 := by
  ext j
  rw [laurentPolyPart_coeff, coeff_zero]
  split_ifs with hj
  · exact coeff_eq_zero_of_lt_order (by omega)
  · rfl

-- With order-one input, P = 0 and Q = 1 realize the strict case at the first convergent.
-- Compute the excess order and the next partial quotient independently.
example (α : LaurentSeries K) (ho : α.order = 1) :
    (polyToLaurentInv 1 * α - polyToLaurentInv 0).order = 1 ∧
    polyToLaurentInv 0 = laurentConvNum α 1 ∧
    polyToLaurentInv 1 = laurentConvDen α 1 ∧
    (laurentPartialQuotient α 1).order = -1 := by
  have hp := polyPart_eq_zero_of_order_one α ho
  refine ⟨by simpa [polyToLaurentInv_zero, polyToLaurentInv_one] using ho,
    by rw [polyToLaurentInv_zero, (laurentConv_one α).1, (laurentPartialQuotient_zero α).1, hp],
    by rw [polyToLaurentInv_one, (laurentConv_one α).2], ?_⟩
  have hα : α ≠ 0 := by
    intro hz
    simp [hz] at ho
  have hinv := order_mul hα (inv_ne_zero hα)
  rw [mul_inv_cancel₀ hα, order_one, ho] at hinv
  have hi : α⁻¹.order = -1 := by omega
  rw [laurentPartialQuotient_eq_polyPart, (laurentPartialQuotient_zero α).2, hp, sub_zero]
  have hc : (laurentPolyPart α⁻¹).coeff (-1) ≠ 0 := by
    rw [laurentPolyPart_coeff, ite_eq_left (by omega), ← hi]
    exact coeff_order_eq_zero.not.mpr (inv_ne_zero hα)
  refine le_antisymm (order_le_of_coeff_ne_zero hc) ?_
  by_contra! h
  have hz := coeff_order_eq_zero.not.mpr (ne_zero_of_coeff_ne_zero hc)
  rw [laurentPolyPart_coeff, coeff_eq_zero_of_lt_order (hi ▸ h), ite_self] at hz
  exact hz rfl

-- Changing P to 1 realizes the boundary: the residual has order zero and the
-- pair equals the sum of the first convergent and its predecessor.
example (α : LaurentSeries K) (ho : α.order = 1) :
    (polyToLaurentInv 1 * α - polyToLaurentInv 1).order = 0 ∧
    polyToLaurentInv 1 = laurentConvNum α 1 + laurentConvNum α 0 ∧
    polyToLaurentInv 1 = laurentConvDen α 1 + laurentConvDen α 0 := by
  have hp := polyPart_eq_zero_of_order_one α ho
  rw [polyToLaurentInv_one, one_mul, (laurentConv_one α).1, (laurentConv_one α).2,
    (laurentConv_zero α).1, (laurentConv_zero α).2, (laurentPartialQuotient_zero α).1, hp,
    zero_add, add_zero]
  have hα : α ≠ 0 := by
    intro hz
    simp [hz] at ho
  have hlt : (1 : LaurentSeries K).orderTop < α.orderTop := by
    rw [← order_eq_orderTop_of_ne_zero hα, ho, orderTop_one]
    decide
  have htop := orderTop_sub hlt
  have hn : 1 - α ≠ 0 := orderTop_ne_top.mp (htop.trans_ne hlt.ne_top)
  rw [← order_eq_orderTop_of_ne_zero hn, orderTop_one, ← WithTop.coe_zero,
    WithTop.coe_eq_coe] at htop
  have he : α - 1 = -(1 - α) := by ring
  exact ⟨by rw [he, order_neg, htop], rfl, rfl⟩

example (α : LaurentSeries K) (hα : LaurentIsIrrational α) (ho : α.order = 1) :
    ∃ (n : ℕ) (c : K), c ≠ 0 ∧
      polyToLaurentInv 0 = HahnSeries.C c * laurentConvNum α (n + 1) ∧
      polyToLaurentInv 1 = HahnSeries.C c * laurentConvDen α (n + 1) ∧
      (laurentPartialQuotient α (n + 1)).order = -1 :=
  (laurent_eq_convergent_of_order α hα 0 1 isCoprime_one_right one_ne_zero).1 1 le_rfl
    (by simpa [polyToLaurentInv_zero, polyToLaurentInv_one] using ho)

end MetaMathlibExt
