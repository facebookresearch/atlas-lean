/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SymmetricPeaksCompositions

open Finset MetaMathlibExt

private def c₁ : Composition 5 := ⟨[2, 1, 1, 1], by intro j h; simp at h; omega, rfl⟩
private def c₂ : Composition 5 := ⟨[1, 2, 1, 1], by intro j h; simp at h; omega, rfl⟩
private def c₃ : Composition 5 := ⟨[1, 1, 2, 1], by intro j h; simp at h; omega, rfl⟩
private def c₄ : Composition 5 := ⟨[1, 1, 1, 2], by intro j h; simp at h; omega, rfl⟩

-- Enumerate the four compositions with one part equal to 2; only the middle two contribute.
example : ∑ c ∈ univ.filter (fun c : Composition 5 => c.length = 4),
    symmetricPeakHeightSum c.blocks = 2 := by
  have h : univ.filter (fun c : Composition 5 => c.length = 4) = {c₁, c₂, c₃, c₄} := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro hc
      have hlen : c.blocks.length = 4 := c.blocks_length.trans hc
      obtain ⟨a, b, d, e, hl⟩ : ∃ a b d e, c.blocks = [a, b, d, e] := by
        rcases he : c.blocks with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩ <;>
          simp only [he, List.length_nil, List.length_cons] at hlen
        all_goals try omega
        have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
        subst t
        exact ⟨a, b, d, e, rfl⟩
      have ha : 0 < a := c.blocks_pos (by simp [hl])
      have hb : 0 < b := c.blocks_pos (by simp [hl])
      have hd : 0 < d := c.blocks_pos (by simp [hl])
      have he : 0 < e := c.blocks_pos (by simp [hl])
      have hsum := c.blocks_sum
      simp only [hl, List.sum_cons, List.sum_nil, Nat.add_zero] at hsum
      have cases : (a = 2 ∧ b = 1 ∧ d = 1 ∧ e = 1) ∨
          (a = 1 ∧ b = 2 ∧ d = 1 ∧ e = 1) ∨
          (a = 1 ∧ b = 1 ∧ d = 2 ∧ e = 1) ∨
          (a = 1 ∧ b = 1 ∧ d = 1 ∧ e = 2) := by omega
      rcases cases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact Or.inl (Composition.ext hl)
      · exact Or.inr (Or.inl (Composition.ext hl))
      · exact Or.inr (Or.inr (Or.inl (Composition.ext hl)))
      · exact Or.inr (Or.inr (Or.inr (Composition.ext hl)))
    · rintro (rfl | rfl | rfl | rfl) <;> rfl
  rw [h, sum_insert (by decide : c₁ ∉ ({c₂, c₃, c₄} : Finset (Composition 5))),
    sum_insert (by decide : c₂ ∉ ({c₃, c₄} : Finset (Composition 5))),
    sum_insert (by decide : c₃ ∉ ({c₄} : Finset (Composition 5))), sum_singleton]
  simp only [symmetricPeakHeightSum_eq_sum_drop, c₁, c₂, c₃, c₄]
  decide

-- At n = k all parts must be 1, so neither starting position contributes.
example : ∑ c ∈ univ.filter (fun c : Composition 4 => c.length = 4),
    symmetricPeakHeightSum c.blocks = 0 := by
  apply sum_eq_zero
  intro c hc
  rw [Composition.eq_ones_iff_length.mpr (mem_filter.mp hc).2, Composition.ones_blocks,
    symmetricPeakHeightSum_eq_sum_drop]
  decide

example : (4 - 2) * ∑ m ∈ Icc 2 (5 - 4 + 1),
    ∑ b ∈ Icc 1 (min (m - 1) ((5 - m - 4 + 3) / 2)),
      (5 - 2 * b - m - 1).choose (4 - 4) * (m - b) = 2 := by decide

example : (4 - 2) * ∑ m ∈ Icc 2 (4 - 4 + 1),
    ∑ b ∈ Icc 1 (min (m - 1) ((4 - m - 4 + 3) / 2)),
      (4 - 2 * b - m - 1).choose (4 - 4) * (m - b) = 0 := by decide

example : ∑ c ∈ univ.filter (fun c : Composition 6 => c.length = 4),
    symmetricPeakHeightSum c.blocks = 6 := by
  rw [symmetricPeakHeightSum_compositions_length 6 4 (by decide)]
  decide
