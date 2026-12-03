/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.TwoRookBlockCancellation

/-! # Two-rook blocks on the two-by-two board -/

open MetaMathlibExt

private def placement : Finset (ℕ × ℕ) := {(0, 0), (1, 0)}

example : filePlacementWeight 2 placement = -1 ∧
    filePlacementWeight 2 {(0, 0), (1, 1)} = 1 := by decide

example : ∑ F ∈ filePlacementBlock 2 [2, 2] placement 0 (0, 0), filePlacementWeight 2 F = 0 := by
  apply sum_filePlacementWeight_block_of_two <;> try decide
  · refine ⟨by decide, ?_⟩
    intro i hi
    have hi₀ : i = 0 := by simpa using hi
    subst i
    decide
  · refine ⟨by decide, ?_, by decide, rfl, ?_⟩
    · intro l hl
      by_cases h : l = 0
      · subst l; exact Or.inr ⟨rfl, le_rfl⟩
      · obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < _ by omega :
          0 < (placement.filter fun c => c.2 / 2 = l).card)
        obtain ⟨hm, he⟩ := Finset.mem_filter.mp hc
        simp only [placement, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> exact (h he.symm).elim
    · intro c _ _; exact Nat.zero_le _
