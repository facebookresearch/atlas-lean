/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum
import MathlibExt.GroupTheory.SumOfElementOrdersCyclic
import MathlibExt.GroupTheory.SumOfElementOrdersRatio

open scoped BigOperators
open MathlibExt.GroupTheory.SumOfElementOrdersRatioWanted

private abbrev Cyclic (n : ℕ) := Multiplicative (ZMod n)
private abbrev KleinFour := Cyclic 2 × Cyclic 2

private theorem comparator_sum (G : Type*) [Group G] [Fintype G] :
    Group.sumOfElementOrders (Cyclic (Fintype.card G)) =
      ∑ d ∈ (Fintype.card G).divisors, d * Nat.totient d := by
  rw [Group.sum_of_element_orders_eq_sum_divisors, Fintype.card_multiplicative, ZMod.card]

-- The trivial group contributes one to both the numerator and the denominator.
example : (sumOfElementOrdersRatio (Cyclic 1)).val = 1 := by
  have hCard : Fintype.card (Cyclic 1) = 1 :=
    (Fintype.card_multiplicative (ZMod 1)).trans (ZMod.card 1)
  have hDen : Group.sumOfElementOrders (Cyclic (Fintype.card (Cyclic 1))) = 1 := by
    rw [comparator_sum (Cyclic 1), hCard] <;> decide +kernel
  rw [(sumOfElementOrdersRatio (Cyclic 1)).property.1]
  change (Group.sumOfElementOrders (Cyclic 1) : ℚ) /
    (Group.sumOfElementOrders (Cyclic (Fintype.card (Cyclic 1))) : ℚ) = 1
  norm_num [Group.sum_of_element_orders_eq_one_of_subsingleton (Cyclic 1), hDen]

private theorem kleinFour_card : Fintype.card KleinFour = 4 := by
  rw [Fintype.card_prod, Fintype.card_multiplicative, ZMod.card]

private theorem kleinFour_sum : Group.sumOfElementOrders KleinFour = 7 := by
  have hsq : ∀ g : KleinFour, g ^ 2 = 1 := by decide
  have horder (g : KleinFour) (hg : g ∈ Finset.univ.erase (1 : KleinFour)) :
      orderOf g = 2 := orderOf_eq_prime (hsq g) (Finset.mem_erase.mp hg).1
  calc
    Group.sumOfElementOrders KleinFour = (∑ g ∈ Finset.univ.erase (1 : KleinFour), orderOf g) + 1 := by
      simpa only [Group.sumOfElementOrders, orderOf_one] using
        (Finset.sum_erase_add Finset.univ orderOf (Finset.mem_univ (1 : KleinFour))).symm
    _ = 7 := by
      rw [Finset.sum_const_nat horder, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, kleinFour_card] <;> decide

-- The Klein four group contributes 1 + 2 + 2 + 2, but the cyclic comparator contributes
-- 1 + 2 + 4 + 4. This also detects division in ℕ before casting and the denominator |G|².
example : (sumOfElementOrdersRatio KleinFour).val = (7 : ℚ) / 11 := by
  have hDen : Group.sumOfElementOrders (Cyclic (Fintype.card KleinFour)) = 11 := by
    rw [comparator_sum KleinFour, kleinFour_card] <;> decide +kernel
  rw [(sumOfElementOrdersRatio KleinFour).property.1]
  change (Group.sumOfElementOrders KleinFour : ℚ) /
    (Group.sumOfElementOrders (Cyclic (Fintype.card KleinFour)) : ℚ) = (7 : ℚ) / 11
  rw [kleinFour_sum, hDen]
