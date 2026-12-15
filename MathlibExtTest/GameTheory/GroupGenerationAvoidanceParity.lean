/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.GroupGenerationAvoidanceParity
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

open MathlibExt.GameTheory.GroupGenerationAvoidance MetaMathlibExt.SpragueGrundy

namespace MathlibExtTest.GameTheory.GroupGenerationAvoidanceParity

private abbrev C₃ := Multiplicative (ZMod 3)
private def start (G : Type) [Group G] [Nontrivial G] : Position G := ⟨∅, by simp⟩
private def identityOnly (G : Type) [Group G] [Nontrivial G] : Position G :=
  ⟨{1}, by rw [Finset.coe_singleton, Subgroup.closure_singleton_one]; exact bot_ne_top⟩

private lemma order_three : Nat.card C₃ = 3 := by
  change Nat.card (ZMod 3) = 3
  rw [Nat.card_eq_fintype_card, ZMod.card]

-- In C₃ the identity is playable, but neither generator is. After choosing the identity
-- there are no replies, not two moves to fictitious terminal generating sets.
example : identityOnly C₃ ∈ moves (start C₃) ∧ moves (identityOnly C₃) = ∅ := by
  refine ⟨mem_moves.mpr ⟨1, by simp [start], rfl⟩, (moves_eq_empty_iff _).mpr ?_⟩
  refine ⟨⊥, ⟨bot_ne_top, ?_⟩, by simp [identityOnly]⟩
  intro H hH
  have hd := H.card_subgroup_dvd_card
  rw [order_three] at hd
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with h | h
  · exact (hH.ne (H.eq_bot_of_card_eq h).symm).elim
  · exact H.eq_top_of_card_eq (h.trans order_three.symm)

example : MetaMathlibExt.SpragueGrundy.Equiv (game (start C₃)) (nimHeap 1) :=
  empty_equiv_one_of_odd_order (order_three ▸ (by decide : Odd 3))

-- In the Klein four group every maximal proper subgroup has two elements. Its start is
-- equivalent to zero, but selecting only the identity gives nimber one, not zero.
private abbrev C₂ := Multiplicative (ZMod 2)
private abbrev V := C₂ × C₂

private lemma max_even (M : Subgroup V) (hM : IsCoatom M) : Nat.card M % 2 = 0 := by
  have h4 : Nat.card V = 4 := by
    change Nat.card (ZMod 2 × ZMod 2) = 4
    simp [Nat.card_eq_fintype_card]
  have hd := M.card_subgroup_dvd_card
  rw [h4] at hd
  have hb := Nat.le_of_dvd (by decide : 0 < 4) hd
  have h1 : Nat.card M ≠ 1 := by
    intro h
    have hbot := M.eq_bot_of_card_eq h
    let H := (⊥ : Subgroup C₂).prod (⊤ : Subgroup C₂)
    let a : C₂ := Multiplicative.ofAdd 1
    have hne : a ≠ 1 := by decide
    have hn : H ≠ ⊥ := by
      intro he
      have hm : ((1, a) : V) ∈ H := ⟨by simp, by simp⟩
      rw [he, Subgroup.mem_bot] at hm
      exact hne (congrArg Prod.snd hm)
    have htop : H ≠ ⊤ := by
      intro he
      have hm : ((a, 1) : V) ∈ H := he ▸ Subgroup.mem_top _
      exact hne (Subgroup.mem_bot.mp hm.1)
    exact htop (hM.2 H (hbot ▸ bot_lt_iff_ne_bot.mpr hn))
  interval_cases h : Nat.card M <;> norm_num [h] at *

example : MetaMathlibExt.SpragueGrundy.Equiv (game (start V)) (nimHeap 0) ∧
    MetaMathlibExt.SpragueGrundy.Equiv (game (identityOnly V)) (nimHeap 1) :=
  ⟨by simpa [start] using equiv_heap_of_uniform_parity 0 max_even (start V),
   by simpa [identityOnly] using equiv_heap_of_uniform_parity 0 max_even (identityOnly V)⟩

end MathlibExtTest.GameTheory.GroupGenerationAvoidanceParity
