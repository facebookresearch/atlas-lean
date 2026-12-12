/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SumOfElementOrdersNormalQuotient
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for the order-sum bound under a normal quotient

We apply
`MathlibExt.GroupTheory.SumOfElementOrdersNormalQuotientWanted.sumOfElementOrdersNormalQuotientLe`
to the Klein four group and an order-two normal subgroup, and to the bottom and top subgroups
of a group of order two. Both the order-sum and normalized conclusions are exercised.

## Main results

The private fixtures are `MathlibExtTest.GroupTheory.SumOfElementOrdersNormalQuotient.C₂`,
`MathlibExtTest.GroupTheory.SumOfElementOrdersNormalQuotient.V₄`, and
`MathlibExtTest.GroupTheory.SumOfElementOrdersNormalQuotient.N`. Their cardinality and order-sum
calculations are `MathlibExtTest.GroupTheory.SumOfElementOrdersNormalQuotient.subgroup_card` and
`MathlibExtTest.GroupTheory.SumOfElementOrdersNormalQuotient.klein_four_sum`.

## References

* M. Baniasad Azad and B. Khosravi, *On two conjectures about the sum of element orders*,
  https://arxiv.org/abs/1905.00815, Lemma 1.3.
* M. Tărnăuceanu, *Detecting structural properties of finite groups by the sum of element orders*,
  https://arxiv.org/abs/1904.03340, equation (1).
-/

namespace MathlibExtTest.GroupTheory.SumOfElementOrdersNormalQuotient

private abbrev C₂ := Multiplicative (ZMod 2)
private abbrev V₄ := C₂ × C₂
private abbrev N : Subgroup V₄ := (MonoidHom.fst C₂ C₂).ker

private theorem subgroup_card : Nat.card N = 2 := by
  rw [Nat.card_eq_fintype_card]
  decide

private theorem klein_four_sum : Group.sumOfElementOrders V₄ = 7 := by
  classical
  have hpow : ∀ g : V₄, g ^ 2 = 1 := by decide
  have horder : ∀ g : V₄, g ≠ 1 → orderOf g = 2 :=
    fun g hg => orderOf_eq_prime (hpow g) hg
  have hcard : Fintype.card V₄ = 4 := by decide
  have hsum := Finset.sum_erase_add (Finset.univ : Finset V₄) orderOf
    (Finset.mem_univ (1 : V₄))
  have herase : (∑ g ∈ Finset.univ.erase (1 : V₄), orderOf g) = 6 := by
    calc
      (∑ g ∈ Finset.univ.erase (1 : V₄), orderOf g) =
          ∑ _g ∈ Finset.univ.erase (1 : V₄), 2 :=
        Finset.sum_congr rfl fun g hg => horder g (Finset.mem_erase.mp hg).1
      _ = 6 := by simp [Finset.card_erase_of_mem, hcard]
  simpa only [herase, orderOf_one, Group.sumOfElementOrders] using hsum.symm

example : N ≠ ⊥ ∧ N ≠ ⊤ := by
  constructor
  · intro h
    have hmem : ((1, Multiplicative.ofAdd 1) : V₄) ∈ N := by decide
    rw [h, Subgroup.mem_bot] at hmem
    have hne : ((1, Multiplicative.ofAdd 1) : V₄) ≠ 1 := by decide
    exact hne hmem
  · intro h
    have hnot : ((Multiplicative.ofAdd 1, 1) : V₄) ∉ N := by decide
    exact hnot (h.symm ▸ Subgroup.mem_top _)

open scoped Classical in
example : 7 ≤ 4 * Group.sumOfElementOrders (V₄ ⧸ N) ∧
    (7 : ℚ) / 16 ≤ Group.squareNormalizedSumOfElementOrders (V₄ ⧸ N) := by
  classical
  have h :=
    MathlibExt.GroupTheory.SumOfElementOrdersNormalQuotientWanted.sumOfElementOrdersNormalQuotientLe
      V₄ N
  have hcard : (Fintype.card V₄ : ℚ) ^ 2 = 16 := by
    norm_num [Fintype.card_prod, Fintype.card_multiplicative, ZMod.card]
  simpa only [subgroup_card, klein_four_sum, Group.squareNormalizedSumOfElementOrders,
    hcard, Nat.cast_ofNat, (by decide : (2 : ℕ) ^ 2 = 4)] using h

open scoped Classical in
example : 3 ≤ Group.sumOfElementOrders (C₂ ⧸ (⊥ : Subgroup C₂)) ∧
    (3 : ℚ) / 4 ≤
      Group.squareNormalizedSumOfElementOrders (C₂ ⧸ (⊥ : Subgroup C₂)) := by
  classical
  have hsum : Group.sumOfElementOrders C₂ = 3 :=
    Group.sum_of_element_orders_eq_three_of_card_eq_two C₂ (by decide)
  have hsigma : Group.squareNormalizedSumOfElementOrders C₂ = (3 : ℚ) / 4 := by
    norm_num [Group.squareNormalizedSumOfElementOrders, hsum,
      Fintype.card_multiplicative, ZMod.card]
  simpa [hsum, hsigma] using
    MathlibExt.GroupTheory.SumOfElementOrdersNormalQuotientWanted.sumOfElementOrdersNormalQuotientLe
      C₂ (⊥ : Subgroup C₂)

example : Group.sumOfElementOrders C₂ ≤ 4 ∧
    Group.squareNormalizedSumOfElementOrders C₂ ≤ 1 := by
  classical
  have h :=
    MathlibExt.GroupTheory.SumOfElementOrdersNormalQuotientWanted.sumOfElementOrdersNormalQuotientLe
      C₂ (⊤ : Subgroup C₂)
  simpa [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card,
    Group.sum_of_element_orders_eq_one_of_subsingleton,
    Group.square_normalized_sum_of_element_orders_eq_one_of_subsingleton] using h

end MathlibExtTest.GroupTheory.SumOfElementOrdersNormalQuotient
