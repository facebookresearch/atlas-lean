/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.WeightedVoting
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# One large party and `m` small parties

Osborne and Rubinstein's Example 295.3: party `0` has `m − 1` seats, parties `1, …, m` have one
seat each, and a coalition wins with at least `m` seats (`largePartyGame m`, a weighted voting
game on `m + 1` players). The predecessors of party `0` in an order are as many as its position,
and all of them are small parties, so they hold as many seats as that position. Party `0` is
therefore pivotal exactly when it is neither first nor last (`isPivotal_largePartyGame_iff`). It is
first in `m!` orders and last in `m!` orders, hence pivotal in `(m + 1)! − 2 · m!` of them, and its
Shapley–Shubik power is `(m − 1)/(m + 1)` (`shapleyFormula_largePartyGame_zero`). Swapping two small
parties leaves every worth unchanged and the value is efficient, so each of them has power
`2/(m (m + 1))` (`shapleyFormula_largePartyGame_succ`).

The theorems assume only `m ≥ 1`, which covers the example's range `m ≥ 2`; for `m = 1` party `0`
has no seat and no power.

## References

* Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory*, MIT Press (1994),
  Examples 294.1 and 295.3, Exercise 289.2 and Definition 291.2.
-/

@[expose] public section

namespace MathlibExt.GameTheory.LargePartyVoting

open Finset
open MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.SimpleGame
open MathlibExt.GameTheory.WeightedVoting

/-- Seats in Example 295.3: party `0` has `m − 1` seats and every other party has one. -/
def largePartyWeights (m : ℕ) (i : Fin (m + 1)) : ℕ :=
  if i = 0 then m - 1 else 1

/-- **Osborne and Rubinstein's Example 295.3**: the weighted voting game with quota `m` in which
party `0` has `m − 1` seats and the `m` other parties one seat each. -/
noncomputable def largePartyGame (m : ℕ) (hm : 0 < m) : CoopGame (Fin (m + 1)) :=
  weightedGame (largePartyWeights m) m hm

variable {m : ℕ}

/-- A coalition of small parties holds one seat per member. -/
theorem sum_largePartyWeights_of_notMem {P : Finset (Fin (m + 1))} (hP : (0 : Fin (m + 1)) ∉ P) :
    ∑ j ∈ P, largePartyWeights m j = P.card := by
  rw [card_eq_sum_ones]
  exact sum_congr rfl fun j hj => by
    have hj0 : j ≠ 0 := fun h => hP (h ▸ hj)
    simp only [largePartyWeights, hj0, ↓reduceIte]

/-- **Party `0` is pivotal exactly when it is neither first nor last.** In the order `e` its
predecessors form a winning coalition with it, but not without it, exactly when its position
`e⁻¹(0)` satisfies `0 < e⁻¹(0) < m`. -/
theorem isPivotal_largePartyGame_iff (hm : 0 < m)
    (e : Fin (Fintype.card (Fin (m + 1))) ≃ Fin (m + 1)) :
    IsPivotal (largePartyGame m hm) ↑(predecessors e 0) 0 ↔
      0 < (e.symm 0 : ℕ) ∧ (e.symm 0 : ℕ) < m := by
  rw [largePartyGame, isPivotal_weightedGame_coe_iff_of_notMem (notMem_predecessors_self e 0),
    sum_largePartyWeights_of_notMem (notMem_predecessors_self e 0), card_predecessors]
  simp only [largePartyWeights, ↓reduceIte]
  omega

/-- Party `0` is pivotal exactly when its predecessors are neither no party nor all small
parties. -/
theorem isPivotal_largePartyGame_iff_predecessors (hm : 0 < m)
    (e : Fin (Fintype.card (Fin (m + 1))) ≃ Fin (m + 1)) :
    IsPivotal (largePartyGame m hm) ↑(predecessors e 0) 0 ↔
      predecessors e 0 ≠ ∅ ∧ predecessors e 0 ≠ univ.erase 0 := by
  have hsub : predecessors e 0 ⊆ univ.erase 0 := fun j hj =>
    mem_erase.mpr ⟨fun h => notMem_predecessors_self e 0 (h ▸ hj), mem_univ j⟩
  have hcard : (univ.erase (0 : Fin (m + 1))).card = m := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  rw [isPivotal_largePartyGame_iff, ← card_predecessors]
  have hle := card_le_card hsub
  constructor
  · rintro ⟨h0, hlt⟩
    refine ⟨fun h => by simp [h] at h0, fun h => by rw [h, hcard] at hlt; omega⟩
  · rintro ⟨h0, hne⟩
    refine ⟨card_pos.mpr (nonempty_iff_ne_empty.mpr h0), ?_⟩
    rcases hle.lt_or_eq with hlt | heq
    · rwa [hcard] at hlt
    · exact absurd (eq_of_subset_of_card_le hsub heq.ge) hne

/-- Orders of the `m + 1` parties, as used by `predecessors`. -/
abbrev Order (m : ℕ) : Type := Fin (Fintype.card (Fin (m + 1))) ≃ Fin (m + 1)

/-- **Party `0` is pivotal in `(m + 1)! − 2 · m!` orders**: it is first in `m!` orders and last in
`m!` orders. -/
theorem card_pivotalOrders_largePartyGame (hm : 0 < m) :
    (pivotalOrders (largePartyGame m hm) 0).card = (m + 1).factorial - 2 * m.factorial := by
  classical
  have hne : (∅ : Finset (Fin (m + 1))) ≠ univ.erase 0 := by
    intro h
    have := congrArg card h
    rw [card_empty, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
    omega
  -- Orders in which party `0` comes first, and in which it comes last.
  have hfirst : (univ.filter fun e : Order m => predecessors e 0 = ∅).card =
      m.factorial := by
    rw [← Fintype.card_subtype, card_orders_predecessors_eq 0 ∅ (notMem_empty 0)]
    simp
  have hlast : (univ.filter fun e : Order m => predecessors e 0 = univ.erase 0).card =
      m.factorial := by
    rw [← Fintype.card_subtype, card_orders_predecessors_eq 0 _ (notMem_erase 0 univ),
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    simp
  have hall : (univ : Finset (Order m)).card = (m + 1).factorial := by
    rw [card_univ, Fintype.card_equiv (Fintype.equivFin (Fin (m + 1))).symm]
    simp only [Fintype.card_fin]
  have hsplit := card_filter_add_card_filter_not
    (s := (univ : Finset (Order m)))
    (fun e => predecessors e 0 = ∅ ∨ predecessors e 0 = univ.erase 0)
  rw [filter_or,
    card_union_of_disjoint (disjoint_filter.mpr fun e _ h1 h2 => hne (h1.symm.trans h2)),
    hfirst, hlast, hall] at hsplit
  have hpiv : pivotalOrders (largePartyGame m hm) 0 =
      univ.filter fun e => ¬ (predecessors e 0 = ∅ ∨ predecessors e 0 = univ.erase 0) := by
    ext e
    simp only [pivotalOrders, mem_filter, mem_univ, true_and,
      isPivotal_largePartyGame_iff_predecessors, not_or]
  rw [hpiv, two_mul, ← hsplit, Nat.add_sub_cancel_left]

/-- **The large party's power in Example 295.3 is `(m − 1)/(m + 1)`** (Osborne and Rubinstein
1994, Example 295.3), from the count of orders in which it is neither first nor last. -/
theorem shapleyFormula_largePartyGame_zero (hm : 0 < m) :
    shapleyFormula (largePartyGame m hm) 0 = ((m : ℝ) - 1) / (m + 1) := by
  rw [shapleyFormula_eq_card_pivotalOrders_div (v := largePartyGame m hm) isZeroOne_weightedGame
    monotone_weightedGame, card_pivotalOrders_largePartyGame hm, Fintype.card_fin]
  have hle : 2 * m.factorial ≤ (m + 1).factorial := by
    rw [Nat.factorial_succ]
    exact Nat.mul_le_mul_right _ (by omega)
  have hpos : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  rw [Nat.cast_sub hle, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- Swapping two small parties does not change the seats. -/
theorem largePartyWeights_swap {i j : Fin (m + 1)} (hi : i ≠ 0) (hj : j ≠ 0) (x : Fin (m + 1)) :
    largePartyWeights m (Equiv.swap i j x) = largePartyWeights m x := by
  rcases eq_or_ne x i with rfl | hxi
  · simp [Equiv.swap_apply_left, largePartyWeights, hi, hj]
  rcases eq_or_ne x j with rfl | hxj
  · simp [Equiv.swap_apply_right, largePartyWeights, hi, hj]
  rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]

/-- **Swapping two small parties leaves every worth unchanged.** -/
theorem largePartyGame_charFun_swap_image (hm : 0 < m) {i j : Fin (m + 1)} (hi : i ≠ 0)
    (hj : j ≠ 0) (S : Set (Fin (m + 1))) :
    (largePartyGame m hm).charFun (Equiv.swap i j '' S) = (largePartyGame m hm).charFun S := by
  obtain ⟨T, rfl⟩ := S.toFinite.exists_finset_coe
  rw [← Equiv.coe_toEmbedding, ← coe_map, largePartyGame, weightedGame_charFun_coe,
    weightedGame_charFun_coe, sum_map]
  simp only [Equiv.coe_toEmbedding, largePartyWeights_swap hi hj]

/-- **Each small party's power in Example 295.3 is `2/(m (m + 1))`.** The Shapley value is symmetric
under swaps of small parties and the powers add up to the grand coalition's worth `1`. -/
theorem shapleyFormula_largePartyGame_succ (hm : 0 < m) (k : Fin m) :
    shapleyFormula (largePartyGame m hm) k.succ = 2 / ((m : ℝ) * (m + 1)) := by
  have hsym (j : Fin m) : shapleyFormula (largePartyGame m hm) j.succ =
      shapleyFormula (largePartyGame m hm) k.succ := by
    have := shapleyFormula_isSymmetric (Equiv.swap j.succ k.succ) (largePartyGame m hm)
      (largePartyGame_charFun_swap_image hm (Fin.succ_ne_zero j) (Fin.succ_ne_zero k)) j.succ
    rwa [Equiv.swap_apply_left, eq_comm] at this
  have hgrand : (largePartyGame m hm).charFun Set.univ = 1 := by
    have hw : m ≤ ∑ i, largePartyWeights m i := by
      rw [Fin.sum_univ_succ]
      simp [largePartyWeights, Fin.succ_ne_zero]
    rw [largePartyGame, weightedGame_charFun_univ]
    simp only [hw, ↓reduceIte]
  have heff := shapleyFormula_isEfficient (largePartyGame m hm)
  rw [hgrand, Fin.sum_univ_succ, sum_congr rfl fun j _ => hsym j, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, shapleyFormula_largePartyGame_zero hm] at heff
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  field_simp at heff ⊢
  linarith

end MathlibExt.GameTheory.LargePartyVoting
