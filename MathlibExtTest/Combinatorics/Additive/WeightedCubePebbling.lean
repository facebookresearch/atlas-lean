/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.WeightedCubePebbling

open MetaMathlibExt.WeightedCubePebbling

namespace MathlibExtTest.Combinatorics.Additive.WeightedCubePebbling

/-- On the cube with the single weight `2`, a payload of natural numbers is good at the bottom
vertex if it is nonempty, and good at the top vertex if it is nonempty with an even sum. -/
def parityGood (v : Vertex [2]) (b : Multiset ℕ) : Prop :=
  b ≠ 0 ∧ ((v : Bool × Unit).1 = true → 2 ∣ b.sum)

/-- `parityGood` is admissible: of two nonempty payloads, one of them or their union has an even
sum. -/
theorem adm_parityGood : Adm [2] parityGood := by
  refine ⟨fun v S hS hS' => ?_, trivial, trivial⟩
  obtain ⟨b₁, b₂, rfl⟩ := Multiset.card_eq_two.mp hS
  have h₁ := (hS' b₁ (by simp)).1
  have h₂ := (hS' b₂ (by simp)).1
  have hsum : ({b₁, b₂} : Multiset (Multiset ℕ)).sum = b₁ + b₂ := by simp
  rw [hsum]
  by_cases e₁ : 2 ∣ b₁.sum
  · exact ⟨b₁, ⟨h₁, fun _ => e₁⟩, le_self_add⟩
  by_cases e₂ : 2 ∣ b₂.sum
  · exact ⟨b₂, ⟨h₂, fun _ => e₂⟩, le_add_self⟩
  refine ⟨b₁ + b₂, ⟨fun h => h₁ (add_eq_zero.mp h).1, fun _ => ?_⟩, le_rfl⟩
  rw [Multiset.sum_add]
  omega

-- Two pebbles with good payloads on the cube `[2]` contain a nonempty sub-multiset of their total
-- payload with an even sum.
example (C : Cfg (Vertex [2]) ℕ) (hC : AllGood parityGood C) (h : 2 ≤ size C) :
    ∃ b : Multiset ℕ, b ≠ 0 ∧ 2 ∣ b.sum ∧ b ≤ pay C := by
  obtain ⟨R, hR, hg, hs⟩ :=
    hasGoodPayloads_top_of_prod_le_size (by decide) (by decide) adm_parityGood hC h
  obtain ⟨b, rfl⟩ := Multiset.card_eq_one.mp hR
  obtain ⟨hb, hb2⟩ := hg b (Multiset.mem_singleton_self b)
  exact ⟨b, hb, hb2 rfl, by simpa using hs⟩

-- The size hypothesis is needed: a single pebble with payload `{1}` has no nonempty
-- sub-multiset with an even sum.
example : ¬ ∃ b : Multiset ℕ, b ≠ 0 ∧ 2 ∣ b.sum ∧ b ≤ {1} := by
  rintro ⟨b, hb, h2, hle⟩
  rcases Multiset.le_singleton.mp hle with rfl | rfl
  · exact hb rfl
  · simp at h2

end MathlibExtTest.Combinatorics.Additive.WeightedCubePebbling
