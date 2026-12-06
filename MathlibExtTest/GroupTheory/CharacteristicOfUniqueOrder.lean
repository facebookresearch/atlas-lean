/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CharacteristicOfUniqueOrder
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-! The order-two subgroup of the cyclic group of order four and the infinite ambient case. -/

namespace MathlibExt.GroupTheory

open Subgroup

private def orderTwo : Subgroup (Multiplicative (ZMod 4)) :=
  zpowers (Multiplicative.ofAdd (2 : ZMod 4))

private theorem orderTwo_card : Nat.card orderTwo = 2 := by
  rw [orderTwo, Nat.card_zpowers, orderOf_ofAdd_eq_addOrderOf]
  change addOrderOf ((2 : ℕ) : ZMod 4) = 2
  exact ZMod.addOrderOf_coe 2 (by decide)

private theorem sq_eq_one_of_mem {K : Subgroup (Multiplicative (ZMod 4))}
    (hK : Nat.card K = 2) {x : Multiplicative (ZMod 4)} (hx : x ∈ K) : x ^ 2 = 1 := by
  have h := congrArg K.subtype (pow_card_eq_one' (x := (⟨x, hx⟩ : K)))
  change x ^ Nat.card K = 1 at h
  rwa [hK] at h

-- The only residues annihilated by doubling in ℤ/4ℤ are 0 and 2.
private theorem mem_orderTwo_iff (x : Multiplicative (ZMod 4)) :
    x ∈ orderTwo ↔ x ^ 2 = 1 := by
  refine ⟨sq_eq_one_of_mem orderTwo_card, fun hx ↦ ?_⟩
  rw [pow_two] at hx
  have hxAdd : x.toAdd + x.toAdd = 0 := hx
  have h : ∀ a : ZMod 4, a + a = 0 → a = 0 ∨ a = 2 := by decide
  rcases h x.toAdd hxAdd with hx0 | hx2
  · have hx1 : x = 1 := hx0
    exact hx1 ▸ orderTwo.one_mem
  · have hx2' : x = Multiplicative.ofAdd (2 : ZMod 4) := hx2
    exact hx2' ▸ mem_zpowers _

-- Independently, every automorphism preserves the equation cutting out this subgroup.
example : orderTwo.Characteristic := by
  apply characteristic_iff_le_comap.mpr
  intro e x hx
  rw [mem_comap, mem_orderTwo_iff, ← map_pow, (mem_orderTwo_iff x).mp hx, map_one]

example : orderTwo.Characteristic := by
  apply characteristic_of_unique_card
  intro K _ hK
  have hcard := hK.trans orderTwo_card
  refine eq_of_le_of_card_ge (fun {x} hx ↦ ?_) (le_of_eq hK.symm)
  exact (mem_orderTwo_iff x).mpr (sq_eq_one_of_mem hcard hx)

example : (⊥ : Subgroup (Multiplicative ℤ)).Characteristic := by
  apply characteristic_of_unique_card
  intro K _ hK
  exact K.eq_bot_of_card_eq (hK.trans card_bot)

end MathlibExt.GroupTheory
