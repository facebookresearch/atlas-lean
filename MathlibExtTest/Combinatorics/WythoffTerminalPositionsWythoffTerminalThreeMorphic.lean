/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WythoffTerminalPositionsWythoffTerminalThreeMorphic

/-!
# Tests for morphic coding of the level-three Wythoff mex pairs

The tests check limit existence, the coding of the first two mex pairs, and separation of
the two mex sequences.

## References

* Antoine Renard and Michel Rigo, *Variants of Wythoff Game With Terminal Positions or
  Blocking Maneuvers*, Journal of Integer Sequences 29 (2026), Article 26.1.6,
  Proposition 24.
-/

namespace MathlibExtTest.Combinatorics.WythoffTerminalPositionsWythoffTerminalThreeMorphic

open MetaMathlibExt

private abbrev subst : Fin 22 → List (Fin 22) := ![[0, 1], [2], [3, 4], [5, 6], [7], [8, 9],
  [10], [11, 12], [13, 12], [14], [15, 16], [14, 17], [18], [14, 17], [19, 12], [18, 20], [21],
  [18], [13, 12], [19, 12], [14], [15, 16]]

private abbrev code : Fin 22 → Bool := fun c =>
  decide (c ∉ ({4, 6, 8, 10, 13, 15, 17, 19, 20} : Finset (Fin 22)))

-- The limit exists and codes the first mex pair (4, 8) at indices 0 and 4.
example : ∃ w : ℕ → Fin 22, IsOmegaLimit subst 0 w ∧ code (w 0) = true ∧ code (w 4) = false := by
  obtain ⟨⟨w, hw⟩, hc⟩ := wythoffTerminal_three_morphic 0
  exact ⟨w, hw, by simpa only [wythoffMexA_zero, wythoffMexB_zero] using hc w hw⟩

-- Every limit codes the second mex pair (5, 10) at indices 1 and 6.
example (w : ℕ → Fin 22) (hw : IsOmegaLimit subst 0 w) :
    code (w 1) = true ∧ code (w 6) = false := by
  have ha : wythoffMexA 3 1 = 5 := wythoffMexA_one 3 (by decide)
  have hb : wythoffMexB 3 1 = 10 := by rw [wythoffMexB, ha]
  simpa only [ha, hb] using (wythoffTerminal_three_morphic 1).2 w hw

/-- The coding separates the two mex sequences: no `a_n` equals any `b_m`. -/
public theorem mex_sequences_disjoint (n m : ℕ) : wythoffMexA 3 n ≠ wythoffMexB 3 m := by
  intro h
  obtain ⟨⟨w, hw⟩, hc⟩ := wythoffTerminal_three_morphic n
  have ha := (hc w hw).1
  have hb := ((wythoffTerminal_three_morphic m).2 w hw).2
  rw [h] at ha
  exact absurd (ha.symm.trans hb) (by decide)

end MathlibExtTest.Combinatorics.WythoffTerminalPositionsWythoffTerminalThreeMorphic
