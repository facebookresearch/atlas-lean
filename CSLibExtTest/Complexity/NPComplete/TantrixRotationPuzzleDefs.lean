/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TantrixRotationPuzzleDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzle

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : TantrixRotationPuzzleInstance) :
    tantrixRotationPuzzleDec (bitEncode i) = true ↔ WellFormed i ∧
        TantrixRotationPuzzleFeasible i := by
  simp [tantrixRotationPuzzleDec, bitDecode_bitEncode]

/-- Only the rotation modulo `6` matters. -/
private theorem colorAt_mod (s : List ℕ) (r e : ℕ) : colorAt s r e = colorAt s (r % 6) e := by
  unfold colorAt
  rw [Nat.add_mod e r, Nat.add_mod e (r % 6), Nat.mod_mod]

/-- Edge `0` faces the neighbour at offset `(1, 1)` and edge `3` the one at `(-1, -1)`. -/
example : edgeDir 0 = (1, 1) ∧ edgeDir 3 = (-1, -1) := ⟨rfl, rfl⟩

/-- Rotating a tile shifts its colors: after one step, edge `1` shows the color of edge `2`. -/
example : colorAt [0, 0, 1, 1, 2, 2] 1 1 = 1 ∧ colorAt [0, 0, 1, 1, 2, 2] 0 1 = 0 := by decide

/-- `0, 0, 1, 1, 2, 2` is a Tantrix tile. -/
example : IsTantrixTile [0, 0, 1, 1, 2, 2] := by unfold IsTantrixTile; decide

/-- Three straight lines `0, 1, 2, 0, 1, 2` are not a Tantrix tile. -/
example : ¬ IsTantrixTile [0, 1, 2, 0, 1, 2] := by unfold IsTantrixTile; decide

/-- A tile with one color on all six edges is not a Tantrix tile. -/
example : ¬ IsTantrixTile [0, 0, 0, 0, 0, 0] := by unfold IsTantrixTile; decide

/-- Two equal tiles at `(0, 0)` and `(1, 1)`, facing across edge `0`. -/
private abbrev pair : TantrixRotationPuzzleInstance := [((0, 0), [0, 0, 1, 1, 2, 2]), ((1, 1), [0,
    0, 1, 1, 2, 2])]

/-- Turning the second tile by three steps matches the shared edge (color `0` on both sides): the
decision problem accepts. -/
example : tantrixRotationPuzzleDec (bitEncode pair) = true := by
  have hw : WellFormed pair := by unfold WellFormed IsTantrixTile; decide
  have hf : TantrixRotationPuzzleFeasible pair := ⟨fun j => if j = 1 then 3 else 0, by decide⟩
  simp [tantrixRotationPuzzleDec, bitDecode_bitEncode, hw, hf]

/-- Three mutually adjacent tiles at `(0, 0)`, `(1, 1)` and `(1, 0)`. -/
private abbrev triple : TantrixRotationPuzzleInstance :=
  [((0, 0), [0, 0, 1, 1, 2, 2]), ((1, 1), [0, 0, 2, 2, 3, 3]), ((1, 0), [1, 1, 2, 3, 2, 3])]

/-- No rotations of the three tiles match all three shared edges. -/
private theorem triple_not_feasible : ¬ TantrixRotationPuzzleFeasible triple := by
  rintro ⟨rot, h⟩
  have c0 := h 0 (by decide) 1 (by decide) 0 (by decide) (by decide) (by decide)
  rw [colorAt_mod _ (rot 0), colorAt_mod _ (rot 1)] at c0
  have c1 := h 0 (by decide) 2 (by decide) 1 (by decide) (by decide) (by decide)
  rw [colorAt_mod _ (rot 0), colorAt_mod _ (rot 2)] at c1
  have c2 := h 1 (by decide) 2 (by decide) 2 (by decide) (by decide) (by decide)
  rw [colorAt_mod _ (rot 1), colorAt_mod _ (rot 2)] at c2
  have key : ∀ a b c : Fin 6, ¬ (colorAt [0, 0, 1, 1, 2, 2] a 0 = colorAt [0, 0, 2, 2, 3, 3] b 3 ∧
        colorAt [0, 0, 1, 1, 2, 2] a 1 = colorAt [1, 1, 2, 3, 2, 3] c 4 ∧
        colorAt [0, 0, 2, 2, 3, 3] b 2 = colorAt [1, 1, 2, 3, 2, 3] c 5) := by decide
  exact key ⟨rot 0 % 6, Nat.mod_lt _ (by decide)⟩ ⟨rot 1 % 6,
      Nat.mod_lt _ (by decide)⟩ ⟨rot 2 % 6, Nat.mod_lt _ (by decide)⟩ ⟨c0, c1, c2⟩

/-- The three tiles are Tantrix tiles at distinct positions, but no rotation matches: the decision
problem rejects. -/
example : WellFormed triple ∧ tantrixRotationPuzzleDec (bitEncode triple) = false :=
  ⟨by unfold WellFormed IsTantrixTile; decide,
    by simp [tantrixRotationPuzzleDec, bitDecode_bitEncode, triple_not_feasible]⟩

/-- Two tiles on one position are malformed; they are not neighbours, so nothing needs to
match. -/
example : TantrixRotationPuzzleFeasible [((0, 0), [0, 0, 1, 1, 2, 2]), ((0, 0), [0, 0, 1, 1, 2,
    2])] ∧
    ¬ WellFormed [((0, 0), [0, 0, 1, 1, 2, 2]), ((0, 0), [0, 0, 1, 1, 2, 2])] :=
  ⟨⟨fun _ => 0, by decide⟩, by unfold WellFormed IsTantrixTile; decide⟩

/-- A lone tile that is not a Tantrix tile is malformed, though it has nothing to match. -/
example : TantrixRotationPuzzleFeasible [((0, 0), [0, 1, 2, 0, 1, 2])] ∧
    ¬ WellFormed [((0, 0), [0, 1, 2, 0, 1, 2])] :=
  ⟨⟨fun _ => 0, by decide⟩, by unfold WellFormed IsTantrixTile; decide⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : tantrixRotationPuzzleDec [true] = false := by
  have h : bitDecode (α := TantrixRotationPuzzleInstance) [true] = none := rfl
  simp [tantrixRotationPuzzleDec, h]

end MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzle
