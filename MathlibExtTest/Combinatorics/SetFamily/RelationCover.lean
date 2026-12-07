/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SetFamily.RelationCover

/-! Tests for finite relation covers with one forbidden choice per point. -/

namespace Finset

-- At the equality threshold, one choice cannot cover the three points.
private theorem no_one_element_cover :
    ¬ ∃ C : Finset (Fin 3), C.card ≤ 1 ∧ ∀ x, ∃ y ∈ C, x ≠ y := by
  rintro ⟨C, hC, hcover⟩
  obtain ⟨y, hy, _⟩ := hcover 0
  obtain ⟨z, hz, hyz⟩ := hcover y
  exact hyz (card_le_one.mp hC y hy z hz)

private theorem one_choice_threshold_eq :
    Fintype.card (Fin 3) * (Fintype.card (Fin 3) - 2) ^ 1 = Fintype.card (Fin 3) ^ 1 := by
  decide

-- With two choices the strict bound holds, and every resulting cover has exactly two elements.
private theorem exists_two_element_cover :
    ∃ C : Finset (Fin 3), C.card = 2 ∧ ∀ x, ∃ y ∈ C, x ≠ y := by
  obtain ⟨C, hC, hcover⟩ :=
    exists_relation_cover_of_card_mul_pow_lt (fun x y : Fin 3 => x ≠ y) 2 2
      (by decide) (by decide)
  have htwo : 2 ≤ C.card :=
    Nat.le_of_not_gt (fun h => no_one_element_cover ⟨C, Nat.le_of_lt_succ h, hcover⟩)
  exact ⟨C, le_antisymm hC htwo, hcover⟩

-- With both types empty, the zero-choice threshold holds and the cover is empty.
private theorem zero_choice_empty_cover :
    ∃ C : Finset (Fin 0), C = ∅ ∧ ∀ x : Fin 0, ∃ y ∈ C, x = y := by
  obtain ⟨C, hC, hcover⟩ :=
    exists_relation_cover_of_card_mul_pow_lt (fun x y : Fin 0 => x = y) 1 0
      (by decide) (by decide)
  exact ⟨C, card_eq_zero.mp (Nat.le_zero.mp hC), hcover⟩

end Finset
