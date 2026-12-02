/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RestrictedCombinationTotalCard

open MetaMathlibExt

-- The empty selection is the only way to choose positions on an empty board.
example : restrictedCombinationTotal ((Finset.Icc 1 3).erase 2) 0 = 1 := by
  rw [restrictedCombinationTotal_eq_card_filter]
  decide

-- The five selections are the empty set, the three singletons, and {1, 3}.
example : restrictedCombinationTotal ((Finset.Icc 1 3).erase 2) 3 = 5 := by
  rw [restrictedCombinationTotal_eq_card_filter]
  decide

-- An independent, finite enumeration for this example. The fuel bounds the list length.
private def smallLists : ℕ → ℕ → Finset (List ℕ)
  | 0, m => if m = 0 then {[]} else ∅
  | fuel + 1, m => if m = 0 then {[]} else
      (({1, 4, 6} : Finset ℕ).filter (· ≤ m)).biUnion
        (fun b => (smallLists fuel (m - b)).image (List.cons b))

private theorem mem_smallLists {fuel m : ℕ} {l : List ℕ} (hm : m ≤ fuel) :
    l ∈ smallLists fuel m ↔ l.sum = m ∧ ∀ b ∈ l, b ∈ ({1, 4, 6} : Finset ℕ) := by
  have pos {b : ℕ} (hb : b ∈ ({1, 4, 6} : Finset ℕ)) : 0 < b := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    omega
  have hz (l : List ℕ) : l = [] ↔ l.sum = 0 ∧ ∀ b ∈ l, b ∈ ({1, 4, 6} : Finset ℕ) := by
    cases l with
    | nil => simp
    | cons b l =>
      simp only [List.cons_ne_nil, List.sum_cons, List.forall_mem_cons, false_iff]
      rintro ⟨h₁, h₂, _⟩
      have := pos h₂
      omega
  induction fuel generalizing m l with
  | zero =>
    obtain rfl : m = 0 := by omega
    simpa [smallLists] using hz l
  | succ fuel ih =>
    by_cases h : m = 0
    · subst m
      simpa [smallLists] using hz l
    simp only [smallLists, ite_eq_right h, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨b, ⟨hb, hbm⟩, t, ht, rfl⟩
      have hp := pos hb
      obtain ⟨hs, ha⟩ := (ih (m := m - b) (by omega)).mp ht
      exact ⟨by rw [List.sum_cons]; omega, List.forall_mem_cons.mpr ⟨hb, ha⟩⟩
    · cases l with
      | nil => simp [Ne.symm h]
      | cons b l =>
        simp only [List.sum_cons, List.forall_mem_cons]
        rintro ⟨hs, hb, ha⟩
        have hp := pos hb
        exact ⟨b, ⟨hb, by omega⟩, l, (ih (by omega)).mpr ⟨by omega, ha⟩, rfl⟩

-- On a board of size six the block lists are [1,1,1,1,1,1], [4,1,1], [1,4,1],
-- [1,1,4] and [6]. The last list encodes the nontrivial run at gap two.
example : Nat.card {c : Composition (3 + 3) //
    ∀ b ∈ c.blocks, b = 1 ∨ (3 + 1 ≤ b ∧ 2 ∣ b - (3 + 1))} = 5 := by
  have hpart (b : ℕ) (hb : b ≤ 6) :
      (b = 1 ∨ (3 + 1 ≤ b ∧ 2 ∣ b - (3 + 1))) ↔ b ∈ ({1, 4, 6} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.dvd_iff_mod_eq_zero]
    omega
  let e : {c : Composition (3 + 3) //
      ∀ b ∈ c.blocks, b = 1 ∨ (3 + 1 ≤ b ∧ 2 ∣ b - (3 + 1))} ≃ ↥(smallLists 6 6) :=
    { toFun := fun c => ⟨c.val.blocks, (mem_smallLists le_rfl).mpr
        ⟨c.val.blocks_sum, fun b hb => (hpart b (c.val.blocks_le hb)).mp (c.property b hb)⟩⟩
      invFun := fun l => by
        obtain ⟨hs, ha⟩ := (mem_smallLists le_rfl).mp l.property
        have hp {b : ℕ} (hb : b ∈ l.val) : 0 < b := by
          have h := ha b hb
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          omega
        refine ⟨⟨l.val, hp, hs⟩, fun b hb => ?_⟩
        exact (hpart b (by
          have h := ha b hb
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          omega)).mpr (ha b hb)
      left_inv := fun c => Subtype.ext (Composition.ext rfl)
      right_inv := fun l => Subtype.ext rfl }
  rw [Nat.card_congr e, Nat.card_eq_finsetCard]
  decide

example : restrictedCombinationTotal ((Finset.Icc 1 3).erase 2) 3 =
    Nat.card {c : Composition (3 + 3) //
      ∀ b ∈ c.blocks, b = 1 ∨ (3 + 1 ≤ b ∧ 2 ∣ b - (3 + 1))} :=
  restrictedCombinationTotal_Icc_erase_eq_card_compositions 2 3 3 (by decide) (by decide)
