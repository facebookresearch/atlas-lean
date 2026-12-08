/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.JigsawPuzzleDefs

namespace MetaMathlibExt.Complexity.NPComplete.JigsawPuzzle

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : JigsawPuzzleInstance) :
    jigsawPuzzleDec (bitEncode i) = true ↔ WellFormed i ∧ JigsawPuzzleFeasible i := by
  simp [jigsawPuzzleDec, bitDecode_bitEncode]

/-- Short name for the instance type. -/
private abbrev Inst : Type := JigsawPuzzleInstance

/-- A piece with four flat edges. -/
private abbrev flat : Piece := ((0, 0), (0, 0), (0, 0), (0, 0))

/-- A piece with a tab of shape `0` on its right edge and flat edges elsewhere. -/
private abbrev tabRight : Piece := ((0, 0), (1, 0), (0, 0), (0, 0))

/-- A piece with a pocket of shape `0` on its left edge and flat edges elsewhere. -/
private abbrev pocketLeft : Piece := ((0, 0), (0, 0), (0, 0), (2, 0))

/-- Two pieces joined by a tab and a pocket fill a `1 × 2` box. -/
private abbrev yes : JigsawPuzzleInstance := ([tabRight, pocketLeft], 1, 2)

/-- A single piece with a tab cannot fill a `1 × 1` box, where all its edges are on the border. -/
private abbrev no : JigsawPuzzleInstance := ([tabRight], 1, 1)

/-- A quarter turn clockwise moves the left edge to the top. -/
example : rotate ((1, 0), (2, 0), (3, 0), (4, 0)) = ((4, 0), (1, 0), (2, 0), (3, 0)) := rfl

/-- Flat edges fit whatever shapes they carry; a tab fits a pocket of the same shape only; a tag
`3` fits nothing. -/
example : Fits (0, 5) (0, 7) ∧ Fits (1, 4) (2, 4) ∧ ¬ Fits (1, 4) (2, 5) ∧
    ¬ Fits (3, 0) (3, 0) := by
  unfold Fits; decide

/-- Placing the tab piece left and the pocket piece right, both unturned, solves `yes`. -/
private theorem yes_feasible : JigsawPuzzleFeasible yes :=
  ⟨fun q => ⟨q.2, by have := q.2.2; simp only at this ⊢; omega⟩, by decide, fun _ => 0,
    by unfold placed Fits; decide, by unfold placed Fits; decide, by unfold placed; decide⟩

/-- The decision problem accepts `yes`. -/
example : jigsawPuzzleDec (bitEncode yes) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, yes_feasible⟩

/-- On the single cell all four edges must be flat, but every rotation of the tab piece keeps its
tab. -/
private theorem no_infeasible : ¬ JigsawPuzzleFeasible no := by
  rintro ⟨place, -, turns, -, -, hb⟩
  obtain ⟨h0, h1, h2, h3⟩ := hb (0, 0)
  have e := (h0 rfl)
  have e1 := h1 rfl
  have e2 := h2 rfl
  have e3 := h3 rfl
  unfold placed at e e1 e2 e3
  generalize place (0, 0) = p at e e1 e2 e3
  generalize turns (0, 0) = k at e e1 e2 e3
  revert e e1 e2 e3
  revert p k
  decide

/-- It rejects the well-formed instance `no`. -/
example : WellFormed no ∧ jigsawPuzzleDec (bitEncode no) = false :=
  ⟨by unfold WellFormed; decide, by simp [jigsawPuzzleDec, bitDecode_bitEncode, no_infeasible]⟩

/-- A box of height `0` is malformed, although with no cells and no pieces nothing is left to
place. -/
example : JigsawPuzzleFeasible (([], 0, 0) : Inst) ∧
    jigsawPuzzleDec (bitEncode (([], 0, 0) : Inst)) = false := by
  have hw : ¬ WellFormed (([], 0, 0) : Inst) := by unfold WellFormed; decide
  refine ⟨⟨fun q => q.1.elim0, ⟨fun q => q.1.elim0, fun p => p.elim0⟩, fun _ => 0,
    fun y => y.elim0, fun y => y.elim0, fun q => q.1.elim0⟩, ?_⟩
  simp [jigsawPuzzleDec, bitDecode_bitEncode, hw]

/-- An edge tag `3` is malformed. -/
example : ¬ WellFormed (([((3, 0), (0, 0), (0, 0), (0, 0))], 1, 1) : Inst) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : jigsawPuzzleDec [true] = false := by
  have h : bitDecode (α := JigsawPuzzleInstance) [true] = none := rfl
  simp [jigsawPuzzleDec, h]

end MetaMathlibExt.Complexity.NPComplete.JigsawPuzzle
