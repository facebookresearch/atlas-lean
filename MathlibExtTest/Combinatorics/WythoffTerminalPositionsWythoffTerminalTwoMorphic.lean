/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WythoffTerminalPositionsWythoffTerminalTwoMorphic

/-!
# Tests for the morphic coding of the level-two Wythoff mex pairs

These tests apply `MetaMathlibExt.wythoffTerminal_two_morphic` to the mex pair
`(a₁, b₁) = (4, 8)`, read off the letters of every limit word there, and derive that no
coordinate `aₙ` equals a coordinate `bₘ`.
-/

namespace MathlibExtTest.Combinatorics.WythoffTerminalPositionsWythoffTerminalTwoMorphic

open MetaMathlibExt

private abbrev subst : Fin 16 → List (Fin 16) := ![[0, 1], [2], [3, 4], [5, 6], [7], [8, 9],
  [10], [11, 12], [10, 13], [14], [10, 13], [5, 6], [15], [5], [8, 9], [11, 12]]

private abbrev code : Fin 16 → Bool := fun c => decide (c ∉ ({3, 5, 7, 10} : Finset (Fin 16)))

-- The limit exists, and some limit word codes the second mex pair (4, 8) at indices 1 and 5.
example : ∃ w : ℕ → Fin 16, IsOmegaLimit subst 0 w ∧ code (w 1) = true ∧ code (w 5) = false := by
  have ha : wythoffMexA 2 1 = 4 := wythoffMexA_one 2 (by decide)
  have hb : wythoffMexB 2 1 = 8 := by rw [wythoffMexB, ha]
  obtain ⟨⟨w, hw⟩, hc⟩ := wythoffTerminal_two_morphic 1
  exact ⟨w, hw, by simpa only [ha, hb] using hc w hw⟩

-- The letter at index 5 of every limit is one of the `b`-coded letters, the one at index 1 is not.
example (w : ℕ → Fin 16) (hw : IsOmegaLimit subst 0 w) :
    w 1 ∉ ({3, 5, 7, 10} : Finset (Fin 16)) ∧ w 5 ∈ ({3, 5, 7, 10} : Finset (Fin 16)) := by
  have ha : wythoffMexA 2 1 = 4 := wythoffMexA_one 2 (by decide)
  have hb : wythoffMexB 2 1 = 8 := by rw [wythoffMexB, ha]
  have h := (wythoffTerminal_two_morphic 1).2 w hw
  simp only [ha, hb] at h
  exact ⟨of_decide_eq_true h.1, not_not.mp (of_decide_eq_false h.2)⟩

-- The coordinates of the mex pairs never meet: the two codings disagree on every limit word.
example (n m : ℕ) : wythoffMexA 2 n ≠ wythoffMexB 2 m := by
  intro h
  obtain ⟨⟨w, hw⟩, hn⟩ := wythoffTerminal_two_morphic n
  have h1 : code (w (wythoffMexA 2 n - 3)) = true := (hn w hw).1
  have h2 : code (w (wythoffMexB 2 m - 3)) = false := ((wythoffTerminal_two_morphic m).2 w hw).2
  rw [h, h2] at h1
  exact Bool.noConfusion h1

end MathlibExtTest.Combinatorics.WythoffTerminalPositionsWythoffTerminalTwoMorphic
