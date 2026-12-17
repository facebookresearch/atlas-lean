/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PenultsOfTak.ThickCross
import MathlibExt.GameTheory.PenultsOfTak.VariableDiamond

namespace MetaMathlibExt

private abbrev SixCell := Fin 6 × Fin 6

-- As a client, on a nonempty class of penults: a penult with 24 tokens on the 6 × 6 board has at
-- least three tokens in the Thick Cross at (1, 1).
example : ∃ S : Finset SixCell, placementPenult takHasRoad S ∧ S.card = 24 ∧
    3 ≤ (S.filter fun p => 1 ≤ (p.1 : ℕ) ∧ (p.1 : ℕ) < 1 + 4 ∧ 1 ≤ (p.2 : ℕ) ∧
      (p.2 : ℕ) < 1 + 4 ∧
      ¬(((p.1 : ℕ) = 1 ∨ (p.1 : ℕ) = 1 + 3) ∧ ((p.2 : ℕ) = 1 ∨ (p.2 : ℕ) = 1 + 3))).card := by
  obtain ⟨S, hS, hcard⟩ := impartialTak_exists_penult_card (n := 6) (x := 24)
    (by decide) (by decide) (by decide)
  exact ⟨S, hS, hcard, impartialTak_penult_thickCross hS (by decide) (by decide)⟩

-- On the 4 × 4 board the Thick Cross at (0, 0) is the board without its corners, so the four
-- corners alone are not a penult.
example : ¬ placementPenult takHasRoad
    ({(0, 0), (0, 3), (3, 0), (3, 3)} : Finset (Fin 4 × Fin 4)) := by
  intro h
  have hbound := impartialTak_penult_thickCross h (r := 0) (c := 0) (by decide) (by decide)
  revert hbound
  decide

private def twoTokens : Finset (Fin 4 × Fin 4) := {(0, 0), (0, 3), (3, 0), (3, 3), (0, 1), (1, 1)}

-- Independently of the theorem, the case of the proof with one token on the rim next to one
-- token in the middle: on the 4 × 4 board, the middle cell (2, 2) diagonal to the middle token
-- is a free move, since no token is adjacent to it, so this position is not a penult.
example : ¬ placementPenult takHasRoad twoTokens := by
  refine not_takPenult_of_cut (p := (2, 2)) (A := (twoTokens : Set (Fin 4 × Fin 4)))
    (by decide) (by decide) ?_ ?_
  · have h : ∀ x ∈ insert ((2, 2) : Fin 4 × Fin 4) twoTokens,
        x.1.val = 0 ∨ x.1.val + 1 = 4 ∨ x.2.val = 0 ∨ x.2.val + 1 = 4 → x ∈ twoTokens := by
      decide
    exact h
  · simp only [takAdjacent_iff_dist_eq_one]
    have h : ∀ x ∈ twoTokens, ∀ y ∈ insert ((2, 2) : Fin 4 × Fin 4) twoTokens,
        Nat.dist x.1.val y.1.val + Nat.dist x.2.val y.2.val = 1 → y ∈ twoTokens := by decide
    exact h

end MetaMathlibExt
