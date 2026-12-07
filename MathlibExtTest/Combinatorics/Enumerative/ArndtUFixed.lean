/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ArndtUFixed

namespace MetaMathlibExt

example : arndtU [1, 2, 1, 4, 1] = [1, 2, 1, 4, 1] ∧
    arndtU [1, 2, 1, 3, 1] ≠ [1, 2, 1, 3, 1] ∧
    arndtU [2, 2] ≠ [2, 2] ∧ arndtU [3, 1] ≠ [3, 1] := by decide

private def fixed (n : ℕ) : Finset (Composition n) :=
  Finset.univ.filter fun c => arndtU c.blocks = c.blocks

-- The first recurrence step is at weight four: zero plus one.
example : (fixed 4).card = (fixed 2).card + (fixed 1).card ∧ (fixed 4).card = 1 := by
  have h : (fixed 4).card = (fixed 2).card + (fixed 1).card :=
    arndtU_fixed_iff_and_count.2.1 4 (by decide)
  exact ⟨h, h.trans (congrArg₂ (· + ·) arndtU_fixed_iff_and_count.2.2.2.1
    arndtU_fixed_iff_and_count.2.2.1)⟩

-- Table 4, weight six: the two fixed lists have different lengths.
example : (fixed 6).map ⟨Composition.blocks, fun _ _ => Composition.ext⟩ =
    ({[1, 4, 1], [1, 2, 1, 2]} : Finset (List ℕ)) := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro xs hxs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxs
    rcases hxs with rfl | rfl
    · let c : Composition 6 := ⟨[1, 4, 1], by decide, by decide⟩
      exact Finset.mem_map.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩, rfl⟩
    · let c : Composition 6 := ⟨[1, 2, 1, 2], by decide, by decide⟩
      exact Finset.mem_map.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩, rfl⟩
  · rw [Finset.card_map]
    change (fixed 6).card ≤ 2
    exact Nat.le_of_eq (arndtU_fixed_iff_and_count.2.2.2.2.2 6 (by decide))

example : (fixed 6).card = 2 := by
  calc
    (fixed 6).card = shiftedPadovanSequence 5 := arndtU_fixed_iff_and_count.2.2.2.2.2 6 (by decide)
    _ = 2 := rfl

end MetaMathlibExt
