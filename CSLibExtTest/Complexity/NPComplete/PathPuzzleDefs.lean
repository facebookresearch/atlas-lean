/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PathPuzzleDefs

namespace MetaMathlibExt.Complexity.NPComplete.PathPuzzle

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : PathPuzzleInstance) :
    pathPuzzleDec (bitEncode i) = true ↔ WellFormed i ∧ PathPuzzleFeasible i := by
  simp [pathPuzzleDec, bitDecode_bitEncode]

/-- One row and two columns, entered from the left of `(0, 0)` and left at the right of `(0, 1)`. -/
private abbrev strip (R : ℕ) : PathPuzzleInstance := ([R], [1, 1], ((0, 0), 2), ((0, 1), 3))

/-- The two cells of the strip are neighbours. -/
private theorem adj_strip (R : ℕ) :
    (gridGraph (strip R)).Adj (⟨0, by simp⟩, ⟨0, by simp⟩) (⟨0, by simp⟩, ⟨1, by simp⟩) := by
  simp [gridGraph, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]

/-- The path through both cells meets the row clue `2` and the column clues `1, 1`. -/
example : pathPuzzleDec (bitEncode (strip 2)) = true := by
  refine (dec_bitEncode _).2 ⟨by unfold WellFormed IsDoor; decide, _, _, rfl, rfl,
    .cons (adj_strip 2) .nil, ?_, ?_, ?_⟩
  · exact SimpleGraph.Walk.IsPath.cons .nil (by simp)
  · intro r
    obtain ⟨r, hr⟩ := r
    obtain rfl : r = 0 := by simpa using hr
    rfl
  · intro c
    obtain ⟨_ | _ | c, hc⟩ := c
    · rfl
    · rfl
    · simp at hc

/-- The row clue `1` cannot be met: a path from one door cell to the other visits both cells of
the row. -/
example : WellFormed (strip 1) ∧ pathPuzzleDec (bitEncode (strip 1)) = false := by
  have hf : ¬ PathPuzzleFeasible (strip 1) := by
    rintro ⟨a, b, ha, hb, W, hW, hR, -⟩
    have hab : a ≠ b := by
      rintro rfl
      rw [ha] at hb
      simp at hb
    have : Subsingleton (Fin ([1] : List ℕ).length) := inferInstanceAs (Subsingleton (Fin 1))
    have h0 := hR ⟨0, by simp⟩
    rw [List.countP_eq_length.2 fun v _ => by
      simp only [decide_eq_true_eq]; exact Subsingleton.elim _ _] at h0
    rw [SimpleGraph.Walk.length_support] at h0
    simp at h0
    exact hab h0.eq
  exact ⟨by unfold WellFormed IsDoor; decide, by simp [pathPuzzleDec, bitDecode_bitEncode, hf]⟩

/-- Two equal doors, and a door on the wrong side of its cell, are malformed. -/
example : ¬ WellFormed (([2], [1, 1], ((0, 0), 2), ((0, 0), 2)) : PathPuzzleInstance) ∧
    ¬ WellFormed (([2], [1, 1], ((0, 0), 3), ((0, 1), 3)) : PathPuzzleInstance) := by
  constructor <;> (unfold WellFormed IsDoor; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : pathPuzzleDec [true] = false := by
  have h : bitDecode (α := PathPuzzleInstance) [true] = none := rfl
  simp [pathPuzzleDec, h]

end MetaMathlibExt.Complexity.NPComplete.PathPuzzle
