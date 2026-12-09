/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import MathlibExt.GroupTheory.CyclicOrIndexTwoOfSquareNormalizedSum
import Mathlib.GroupTheory.SpecificGroups.Cyclic

namespace MathlibExtTest.GroupTheory.CyclicOrIndexTwoOfSquareNormalizedSum

open MathlibExt.GroupTheory.CyclicOrIndexTwoOfSquareNormalizedSumWanted

-- Corollaries isolating each case of the dichotomy.
private theorem isCyclic_of_sum_ge_third_of_forall_index_ne_two
    (G : Type*) [Group G] [Fintype G]
    (hσ : 1 / 3 ≤ Group.squareNormalizedSumOfElementOrders G)
    (hno : ∀ x : G, (Subgroup.zpowers x).index ≠ 2) : IsCyclic G := by
  rcases cyclic_or_index_two_of_square_normalized_sum_ge_third G hσ with h | ⟨x, hx⟩
  · exact h
  · exact absurd hx (hno x)

private theorem exists_index_two_of_sum_ge_third_of_not_isCyclic
    (G : Type*) [Group G] [Fintype G]
    (hσ : 1 / 3 ≤ Group.squareNormalizedSumOfElementOrders G)
    (hncyc : ¬IsCyclic G) : ∃ x : G, (Subgroup.zpowers x).index = 2 := by
  rcases cyclic_or_index_two_of_square_normalized_sum_ge_third G hσ with h | h
  · exact absurd h hncyc
  · exact h

-- Both conclusions hold for `C₂`; the theorem applies to a group of order two.
private abbrev C₂ := Multiplicative (ZMod 2)

private theorem c2_card : Fintype.card C₂ = 2 :=
  (Fintype.card_multiplicative (ZMod 2)).trans (ZMod.card 2)

private theorem c2_sum : Group.sumOfElementOrders C₂ = 3 :=
  Group.sum_of_element_orders_eq_three_of_card_eq_two C₂ c2_card

private theorem c2_sigma : 1 / 3 ≤ Group.squareNormalizedSumOfElementOrders C₂ := by
  simp only [Group.squareNormalizedSumOfElementOrders, c2_sum, c2_card]
  norm_num

example : IsCyclic C₂ ∨ ∃ x : C₂, (Subgroup.zpowers x).index = 2 :=
  cyclic_or_index_two_of_square_normalized_sum_ge_third C₂ c2_sigma

-- The cyclic case fires on `C₃`, whose normalized sum is `7 / 9`.
private abbrev C₃ := Multiplicative (ZMod 3)

private theorem c3_card : Fintype.card C₃ = 3 :=
  (Fintype.card_multiplicative (ZMod 3)).trans (ZMod.card 3)

private theorem c3_univ : (Finset.univ : Finset C₃) =
    {1, Multiplicative.ofAdd 1, Multiplicative.ofAdd 2} := by
  decide

private theorem c3_order1 : orderOf (Multiplicative.ofAdd (1 : ZMod 3)) = 3 := by
  have hpow : (Multiplicative.ofAdd (1 : ZMod 3)) ^ 3 = 1 := by decide
  have hne : Multiplicative.ofAdd (1 : ZMod 3) ≠ 1 := by decide
  exact @orderOf_eq_prime _ _ _ 3 ⟨by decide⟩ hpow hne

private theorem c3_order2 : orderOf (Multiplicative.ofAdd (2 : ZMod 3)) = 3 := by
  have hpow : (Multiplicative.ofAdd (2 : ZMod 3)) ^ 3 = 1 := by decide
  have hne : Multiplicative.ofAdd (2 : ZMod 3) ≠ 1 := by decide
  exact @orderOf_eq_prime _ _ _ 3 ⟨by decide⟩ hpow hne

private theorem c3_sum : Group.sumOfElementOrders C₃ = 7 := by
  simp only [Group.sumOfElementOrders, c3_univ]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    orderOf_one, c3_order1, c3_order2]
  omega

private theorem c3_sigma : 1 / 3 ≤ Group.squareNormalizedSumOfElementOrders C₃ := by
  simp only [Group.squareNormalizedSumOfElementOrders, c3_sum, c3_card]
  norm_num

-- No element of `C₃` generates a subgroup of index `2`.
private theorem c3_no_index_two : ∀ x : C₃, (Subgroup.zpowers x).index ≠ 2 := by
  intro x hx
  have hdvd : orderOf x ∣ 3 := by
    have h := orderOf_dvd_card (x := x)
    rwa [c3_card] at h
  have hp3 : Nat.Prime 3 := by decide
  have hord : orderOf x = 1 ∨ orderOf x = 3 := (Nat.dvd_prime hp3).mp hdvd
  have hmul := Subgroup.index_mul_card (Subgroup.zpowers x)
  simp only [Nat.card_eq_fintype_card, Fintype.card_zpowers, c3_card] at hmul
  rw [hx] at hmul
  omega

example : IsCyclic C₃ :=
  isCyclic_of_sum_ge_third_of_forall_index_ne_two C₃ c3_sigma c3_no_index_two

-- The index-two case fires on the Klein four group `V₄`, whose normalized sum is `7 / 16`.
private abbrev V₄ := Multiplicative (ZMod 2 × ZMod 2)

private theorem v4_card : Fintype.card V₄ = 4 := by
  rw [Fintype.card_multiplicative, Fintype.card_prod, ZMod.card 2]

private theorem v4_univ : (Finset.univ : Finset V₄) = {1, Multiplicative.ofAdd (0, 1),
    Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (1, 1)} := by
  decide

private theorem v4_order01 :
    orderOf (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2)) = 2 := by
  have hpow : (Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2)) ^ 2 = 1 := by decide
  have hne : Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2) ≠ 1 := by decide
  exact @orderOf_eq_prime _ _ _ 2 ⟨Nat.prime_two⟩ hpow hne

private theorem v4_order10 :
    orderOf (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)) = 2 := by
  have hpow : (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)) ^ 2 = 1 := by decide
  have hne : Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2) ≠ 1 := by decide
  exact @orderOf_eq_prime _ _ _ 2 ⟨Nat.prime_two⟩ hpow hne

private theorem v4_order11 :
    orderOf (Multiplicative.ofAdd ((1, 1) : ZMod 2 × ZMod 2)) = 2 := by
  have hpow : (Multiplicative.ofAdd ((1, 1) : ZMod 2 × ZMod 2)) ^ 2 = 1 := by decide
  have hne : Multiplicative.ofAdd ((1, 1) : ZMod 2 × ZMod 2) ≠ 1 := by decide
  exact @orderOf_eq_prime _ _ _ 2 ⟨Nat.prime_two⟩ hpow hne

private theorem v4_sum : Group.sumOfElementOrders V₄ = 7 := by
  simp only [Group.sumOfElementOrders, v4_univ]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, orderOf_one, v4_order01, v4_order10,
    v4_order11]
  omega

private theorem v4_sigma : 1 / 3 ≤ Group.squareNormalizedSumOfElementOrders V₄ := by
  simp only [Group.squareNormalizedSumOfElementOrders, v4_sum, v4_card]
  norm_num

-- Every element of `V₄` squares to `1`.
private theorem v4_sq : ∀ x : V₄, x ^ 2 = 1 := by decide

-- `V₄` is not cyclic: a generator would have order `4`, but every element has order
-- dividing `2`.
private theorem v4_not_cyclic : ¬IsCyclic V₄ := by
  intro hc
  obtain ⟨g, hg⟩ := @IsCyclic.exists_ofOrder_eq_natCard V₄ _ hc
  have h2 : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one (v4_sq g)
  rw [hg, Nat.card_eq_fintype_card, v4_card] at h2
  exact absurd h2 (by decide)

example : ∃ x : V₄, (Subgroup.zpowers x).index = 2 :=
  exists_index_two_of_sum_ge_third_of_not_isCyclic V₄ v4_sigma v4_not_cyclic

end MathlibExtTest.GroupTheory.CyclicOrIndexTwoOfSquareNormalizedSum
