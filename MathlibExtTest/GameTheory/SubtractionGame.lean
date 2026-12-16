/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SubtractionGame

/-! Client tests for normal-play subtraction games. -/

namespace MetaMathlibExt.SpragueGrundy.SubtractionGame

private theorem symmetricMoves : IsMaxSymmetric ({1, 3, 4} : Finset ℕ) 4 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro s hs
    simp at hs
    omega
  · intro s hpos hle hs
    simp at hs ⊢
    omega

example : (game ({1, 3, 4} : Finset ℕ) 10).start = 10 := rfl

example : 7 ∈ (game ({1, 3, 4} : Finset ℕ) 10).moves 10 :=
  mem_game_moves.mpr ⟨3, by decide, by decide, by decide, rfl⟩

-- Zero and oversized subtractions are both illegal.
example : (game ({0, 1, 4} : Finset ℕ) 2).moves 2 = {1} := by
  ext q
  change q ∈ (game ({0, 1, 4} : Finset ℕ) 2).moves 2 ↔ q ∈ ({1} : Finset ℕ)
  rw [mem_game_moves]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨s, hs, hpos, hle, rfl⟩
    omega
  · rintro rfl
    exact ⟨1, by simp, by decide, by decide, rfl⟩

example : IsP (game ({1, 3, 4} : Finset ℕ) 8) 0 := by
  rw [isP_game_iff]
  omega

example : ¬ IsP (game ({1, 3, 4} : Finset ℕ) 8) 4 := by
  intro h
  apply (isP_game_iff _ _ _).mp h 4 (by decide) (by decide) (by decide)
  rw [isP_game_iff]
  omega

example : 3 ∈ ({1, 3, 4} : Finset ℕ) :=
  (symmetricMoves.mem_iff_sub_mem (s := 3) (by decide) (by decide)).mpr (by decide)

-- A positive period carries the initial loss to a strictly larger heap.
example : ∃ p : ℕ, 0 < p ∧ IsP (game ({1, 3, 4} : Finset ℕ) 8) p := by
  obtain ⟨p, hp, hperiod⟩ := symmetricMoves.periodic_isP 8
  refine ⟨p, hp, hperiod.eq.symm ▸ ?_⟩
  rw [isP_game_iff]
  omega

example : ¬ IsMaxSymmetric ({1, 4} : Finset ℕ) 4 := by
  intro h
  have hmem : 3 ∈ ({1, 4} : Finset ℕ) :=
    (h.mem_iff_sub_mem (s := 3) (by decide) (by decide)).mpr (by decide)
  exact (by decide : 3 ∉ ({1, 4} : Finset ℕ)) hmem

example : ¬ IsMaxSymmetric ({0, 1} : Finset ℕ) 1 := by
  intro h
  exact (Nat.lt_irrefl 0) (h.2.1 0 (by decide)).1

end MetaMathlibExt.SpragueGrundy.SubtractionGame
