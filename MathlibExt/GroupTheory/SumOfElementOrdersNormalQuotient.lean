/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SumOfElementOrders
public import MathlibExt.GroupTheory.SumOfElementOrdersNormalized
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Order-sum bound under a normal quotient

The theorem
`MathlibExt.GroupTheory.SumOfElementOrdersNormalQuotientWanted.sumOfElementOrdersNormalQuotientLe`
bounds the sum of element orders of a finite group by the square of the cardinality of a normal
subgroup times the quotient order sum, and proves the corresponding normalized inequality.
The private helper
`MathlibExt.GroupTheory.SumOfElementOrdersNormalQuotientWanted.order_le_quotient_order_mul_card`
bounds orders in each coset. The proof then sums using the quotient–subgroup equivalence.

## Main results

* `MathlibExt.GroupTheory.SumOfElementOrdersNormalQuotientWanted.sumOfElementOrdersNormalQuotientLe`

## References

* M. Baniasad Azad and B. Khosravi, *On two conjectures about the sum of element orders*,
  https://arxiv.org/abs/1905.00815, Lemma 1.3.
* M. Tărnăuceanu, *Detecting structural properties of finite groups by the sum of element orders*,
  https://arxiv.org/abs/1904.03340, equation (1).
-/

open scoped BigOperators

@[expose] public section

namespace MathlibExt.GroupTheory.SumOfElementOrdersNormalQuotientWanted

private theorem order_le_quotient_order_mul_card
    (G : Type*) [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (g : G) :
    orderOf g ≤ Nat.card N * orderOf (QuotientGroup.mk' N g) := by
  have hmem : g ^ orderOf (QuotientGroup.mk' N g) ∈ N := by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' N (g ^ orderOf (QuotientGroup.mk' N g)) = 1
    simpa only [map_pow] using pow_orderOf_eq_one (QuotientGroup.mk' N g)
  have hpow : g ^ (Nat.card N * orderOf (QuotientGroup.mk' N g)) = 1 := by
    have h := congrArg (fun x : N => (x : G))
      (pow_card_eq_one' (x := (⟨g ^ orderOf (QuotientGroup.mk' N g), hmem⟩ : N)))
    simpa only [Subgroup.coe_pow, Subgroup.coe_one, ← pow_mul, Nat.mul_comm] using h
  exact orderOf_le_of_pow_eq_one (Nat.mul_pos Nat.card_pos (orderOf_pos _)) hpow

/-- **Order-sum bound under a normal quotient.** For a finite group `G` and a normal subgroup
`N`, `ψ(G) ≤ |N|² ψ(G/N)`, where `ψ` is `Group.sumOfElementOrders`, `|N|` is `Nat.card N`,
and `G/N` is `G ⧸ N`. Equivalently, `σ(G) ≤ σ(G/N)`, where `σ` is
`Group.squareNormalizedSumOfElementOrders`. The endpoints `N = ⊥` and `N = ⊤` are included.
The `Fintype (G ⧸ N)` instance follows from `G` finite and is supplied as a hypothesis.

Sources: M. Baniasad Azad and B. Khosravi, *On two conjectures about the sum of element orders*,
https://arxiv.org/abs/1905.00815, Lemma 1.3; M. Tărnăuceanu, *Detecting structural properties of
finite groups by the sum of element orders*, https://arxiv.org/abs/1904.03340, equation (1). -/
public theorem sumOfElementOrdersNormalQuotientLe
    (G : Type*) [Group G] [Fintype G]
    (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)] :
    Group.sumOfElementOrders G ≤ (Nat.card N) ^ 2 * Group.sumOfElementOrders (G ⧸ N) ∧
    Group.squareNormalizedSumOfElementOrders G ≤
      Group.squareNormalizedSumOfElementOrders (G ⧸ N)
    := by
  classical
  let : Fintype N := Fintype.ofFinite N
  have hsum : Group.sumOfElementOrders G ≤
      (Nat.card N) ^ 2 * Group.sumOfElementOrders (G ⧸ N) := by
    let e : G ≃ (G ⧸ N) × N := Subgroup.groupEquivQuotientProdSubgroup
    have hfst (g : G) : (e g).1 = QuotientGroup.mk' N g := rfl
    have hquot : (∑ g : G, orderOf (QuotientGroup.mk' N g)) =
        Nat.card N * Group.sumOfElementOrders (G ⧸ N) := by
      calc
        (∑ g : G, orderOf (QuotientGroup.mk' N g)) =
            ∑ p : (G ⧸ N) × N, orderOf p.1 := by
          simpa only [hfst] using e.sum_comp (fun p => orderOf p.1)
        _ = Nat.card N * Group.sumOfElementOrders (G ⧸ N) := by
          simp [Fintype.sum_prod_type, Group.sumOfElementOrders, ← Nat.card_eq_fintype_card,
            Finset.mul_sum, Nat.mul_comm]
    calc
      Group.sumOfElementOrders G ≤
          ∑ g : G, Nat.card N * orderOf (QuotientGroup.mk' N g) :=
        Finset.sum_le_sum fun g _ => order_le_quotient_order_mul_card G N g
      _ = (Nat.card N) ^ 2 * Group.sumOfElementOrders (G ⧸ N) := by
        rw [← Finset.mul_sum, hquot, pow_two, mul_assoc]
  refine ⟨hsum, ?_⟩
  have hrat : (Group.sumOfElementOrders G : ℚ) ≤
      (Nat.card N : ℚ) ^ 2 * (Group.sumOfElementOrders (G ⧸ N) : ℚ) := by
    exact_mod_cast hsum
  have hcard : (Fintype.card G : ℚ) =
      (Fintype.card (G ⧸ N) : ℚ) * (Nat.card N : ℚ) := by
    simp only [← Nat.card_eq_fintype_card]
    exact_mod_cast N.card_eq_card_quotient_mul_card_subgroup
  unfold Group.squareNormalizedSumOfElementOrders
  apply (div_le_div_iff₀
    (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 2)
    (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 2)).mpr
  rw [hcard]
  calc
    (Group.sumOfElementOrders G : ℚ) * (Fintype.card (G ⧸ N) : ℚ) ^ 2 ≤
        ((Nat.card N : ℚ) ^ 2 * Group.sumOfElementOrders (G ⧸ N)) *
          (Fintype.card (G ⧸ N) : ℚ) ^ 2 :=
      mul_le_mul_of_nonneg_right hrat (sq_nonneg _)
    _ = (Group.sumOfElementOrders (G ⧸ N) : ℚ) *
        ((Fintype.card (G ⧸ N) : ℚ) * (Nat.card N : ℚ)) ^ 2 := by ring

end MathlibExt.GroupTheory.SumOfElementOrdersNormalQuotientWanted
