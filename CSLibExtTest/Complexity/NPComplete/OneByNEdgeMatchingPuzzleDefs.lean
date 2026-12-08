/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OneByNEdgeMatchingPuzzleDefs

namespace MetaMathlibExt.Complexity.NPComplete.OneByNEdgeMatchingPuzzle

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : OneByNEdgeMatchingPuzzleInstance) :
    oneByNEdgeMatchingPuzzleDec (bitEncode i) = true ↔
      WellFormed i ∧ EdgeMatchingPuzzle.EdgeMatchingPuzzleFeasible (strip i) := by
  simp [oneByNEdgeMatchingPuzzleDec, bitDecode_bitEncode]

/-- A rotation moves the left colour to the top: `(t, r, b, l) ↦ (l, t, r, b)`. -/
example : EdgeMatchingPuzzle.rotate (1, 2, 3, 4) = (4, 1, 2, 3) := rfl

/-- The strip of a list of tiles has one row and one column per tile. -/
example : strip [(0, 1, 0, 0), (0, 0, 0, 1)] = ([(0, 1, 0, 0), (0, 0, 0, 1)], 1, 2) := rfl

/-- The identity placement of the two tiles of a strip. -/
private def idPlace : Fin 1 × Fin 2 → Fin 2 := fun p => p.2

/-- The identity placement is a bijection. -/
private theorem idPlace_bijective : Function.Bijective idPlace :=
  ⟨fun _ _ h => Prod.ext (Subsingleton.elim _ _) h, fun x => ⟨(0, x), rfl⟩⟩

/-- Tile `0` has right colour `1` and tile `1` left colour `1`: side by side and unturned, they
match. -/
example :
    oneByNEdgeMatchingPuzzleDec (bitEncode ([(0, 1, 0, 0), (0, 0, 0,
        1)] : OneByNEdgeMatchingPuzzleInstance)) =
    true := by
  have hw : WellFormed ([(0, 1, 0, 0), (0, 0, 0, 1)] : OneByNEdgeMatchingPuzzleInstance) := by
    unfold WellFormed; decide
  have hf : EdgeMatchingPuzzle.EdgeMatchingPuzzleFeasible (strip [(0, 1, 0, 0), (0, 0, 0, 1)]) := by
    exact ⟨idPlace, idPlace_bijective, fun _ => 0, by decide, by decide⟩
  simp [oneByNEdgeMatchingPuzzleDec, bitDecode_bitEncode, hw, hf]

/-- Rotations are allowed: turned once, the tile `(1, 0, 0, 0)` shows right colour `1`. -/
example : EdgeMatchingPuzzle.EdgeMatchingPuzzleFeasible (strip [(1, 0, 0, 0), (0, 0, 0, 1)]) := by
  exact ⟨idPlace, idPlace_bijective, fun p => if (p.2 : ℕ) = 0 then 1 else 0, by decide,
    by decide⟩

/-- A uniformly coloured tile of colour `0` and one of colour `1` never match, however placed and
turned: the well-formed instance is rejected. -/
example : WellFormed ([(0, 0, 0, 0), (1, 1, 1, 1)] : OneByNEdgeMatchingPuzzleInstance) ∧
    oneByNEdgeMatchingPuzzleDec (bitEncode ([(0, 0, 0, 0), (1, 1, 1,
        1)] : OneByNEdgeMatchingPuzzleInstance)) =
      false := by
  have h : ¬ EdgeMatchingPuzzle.EdgeMatchingPuzzleFeasible (strip [(0, 0, 0, 0), (1, 1, 1,
      1)]) := by
    rintro ⟨place, hbij, turns, hrow, -⟩
    have hm := hrow ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ rfl
    have hne : place (⟨0, by decide⟩, ⟨0, by decide⟩) ≠ place (⟨0, by decide⟩, ⟨1, by decide⟩) :=
      fun e => absurd (congrArg (fun p => (p.2 : ℕ)) (hbij.1 e)) (by decide)
    simp only [EdgeMatchingPuzzle.placed] at hm
    revert hm hne
    generalize place (⟨0, by decide⟩, ⟨0, by decide⟩) = a
    generalize place (⟨0, by decide⟩, ⟨1, by decide⟩) = b
    generalize turns (⟨0, by decide⟩, ⟨0, by decide⟩) = k
    generalize turns (⟨0, by decide⟩, ⟨1, by decide⟩) = l
    revert a b k l
    decide
  exact ⟨by unfold WellFormed; decide, by simp [oneByNEdgeMatchingPuzzleDec, bitDecode_bitEncode,
      h]⟩

/-- The empty strip is malformed, although the empty placement trivially solves it. -/
example : EdgeMatchingPuzzle.EdgeMatchingPuzzleFeasible (strip []) ∧
    ¬ WellFormed ([] : OneByNEdgeMatchingPuzzleInstance) :=
  ⟨⟨fun p => p.2.elim0, ⟨fun a => a.2.elim0, fun b => b.elim0⟩, fun _ => 0,
    fun _ x => x.elim0, fun _ _ x => x.elim0⟩, fun h => h rfl⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : oneByNEdgeMatchingPuzzleDec [true] = false := by
  have h : bitDecode (α := OneByNEdgeMatchingPuzzleInstance) [true] = none := rfl
  simp [oneByNEdgeMatchingPuzzleDec, h]

end MetaMathlibExt.Complexity.NPComplete.OneByNEdgeMatchingPuzzle
