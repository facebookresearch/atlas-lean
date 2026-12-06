/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RightTrominoTilingDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.Complexity.NPComplete.RightTrominoTiling

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : RightTrominoTilingInstance) :
    rightTrominoTilingDec (bitEncode i) = true ↔ WellFormed i ∧ RightTrominoTilingFeasible i := by
  simp [rightTrominoTilingDec, bitDecode_bitEncode]

/-- Every right tromino has three cells. -/
private theorem trominoCells_length (o : Fin 4) (p : ℕ × ℕ) : (trominoCells o p).length = 3 := by
  fin_cases o <;> rfl

/-- The cells of a list of trominoes number three per tile. -/
private theorem tiles_length (tiles : List (Fin 4 × (ℕ × ℕ))) :
    (tiles.flatMap fun t => trominoCells t.1 t.2).length = 3 * tiles.length := by
  induction tiles with
  | nil => rfl
  | cons t ts ih => simp [List.flatMap_cons, trominoCells_length, ih]; ring

/-- The L-shaped region `(0, 0)`, `(1, 0)`, `(0, 1)`. -/
private abbrev ell : RightTrominoTilingInstance := [(0, 0), (1, 0), (0, 1)]

/-- The L shape is one tromino: the block at `(0, 0)` without its cell number `3`. -/
example : rightTrominoTilingDec (bitEncode ell) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, [(3, (0, 0))], List.Perm.refl _⟩

/-- A single cell is not tiled: tilings cover a multiple of three cells. -/
private theorem one_cell_infeasible :
    ¬ RightTrominoTilingFeasible ([(0, 0)] : RightTrominoTilingInstance) := by
  rintro ⟨tiles, h⟩
  have := h.length_eq
  rw [tiles_length] at this
  simp at this

/-- The decision problem rejects the single cell, a well-formed instance. -/
example : rightTrominoTilingDec (bitEncode ([(0, 0)] : RightTrominoTilingInstance)) = false := by
  cases hd : rightTrominoTilingDec (bitEncode ([(0, 0)] : RightTrominoTilingInstance))
  · rfl
  · exact absurd ((dec_bitEncode _).1 hd).2 one_cell_infeasible

/-- Rotation `o` leaves out cell `o` of the block: rotation `0` drops the lower left cell. -/
example : trominoCells 0 (5, 5) = [(6, 5), (5, 6), (6, 6)] := rfl

/-- Malformed: the L shape listed twice. Two copies of the same tromino cover it with
multiplicity, so the feasibility predicate alone accepts it; `WellFormed` rejects the repeated
cells. -/
example : RightTrominoTilingFeasible (ell ++ ell) ∧
    rightTrominoTilingDec (bitEncode (ell ++ ell)) = false := by
  refine ⟨⟨[(3, (0, 0)), (3, (0, 0))], List.Perm.refl _⟩, ?_⟩
  cases hd : rightTrominoTilingDec (bitEncode (ell ++ ell))
  · rfl
  · exact absurd ((dec_bitEncode _).1 hd).1 (by unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : rightTrominoTilingDec [true] = false := by
  have h : bitDecode (α := RightTrominoTilingInstance) [true] = none := rfl
  simp [rightTrominoTilingDec, h]

end MetaMathlibExt.Complexity.NPComplete.RightTrominoTiling
