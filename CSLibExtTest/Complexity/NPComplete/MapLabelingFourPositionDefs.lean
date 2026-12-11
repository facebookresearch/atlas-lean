/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MapLabelingFourPositionDefs
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.MapLabelingFourPosition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : MapLabelingFourPositionInstance) :
    mapLabelingFourPositionDec (bitEncode i) = true ↔
      WellFormed i ∧ MapLabelingFourPositionFeasible i := by
  simp [mapLabelingFourPositionDec, bitDecode_bitEncode]

/-- Points with integer coordinates `(x, 0)` for the listed `x ≥ 0`, and `σ = p / 1`. -/
private abbrev row (xs : List ℕ) (p : ℕ) : MapLabelingFourPositionInstance :=
  (xs.map fun x => ((x, 0), (0, 0)), p, 1)

/-- Points `(0, 0)` and `(5, 0)` with unit labels: both labels at the lower left corners are
`5` apart. -/
private theorem two_feasible : MapLabelingFourPositionFeasible (row [0, 5] 1) :=
  ⟨fun _ => 0, fun _ => 0, by unfold AtLeast; decide⟩

/-- The points of `row [0, 1, 2, 3, 4] 10` have `x`-coordinates in `[0, 4]`. -/
private theorem five_x : ∀ j : Fin (points (row [0, 1, 2, 3, 4] 10)).length,
    0 ≤ (points (row [0, 1, 2, 3, 4] 10))[j].1 ∧ (points (row [0, 1, 2, 3, 4] 10))[j].1 ≤ 4 := by
  decide

/-- The points of `row [0, 1, 2, 3, 4] 10` have `y`-coordinate `0`. -/
private theorem five_y : ∀ j : Fin (points (row [0, 1, 2, 3, 4] 10)).length,
    (points (row [0, 1, 2, 3, 4] 10))[j].2 = 0 := by
  decide

/-- Five points within `4` of each other with labels of side `10`: two of them use the same
corner, and their labels overlap. -/
private theorem five_infeasible :
    ¬ MapLabelingFourPositionFeasible (row [0, 1, 2, 3, 4] 10) := by
  rintro ⟨a, b, h⟩
  have hcard : Fintype.card (Fin 2 × Fin 2) <
      Fintype.card (Fin (points (row [0, 1, 2, 3, 4] 10)).length) := by
    simp [points]
  obtain ⟨j, k, hjk, hab⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun j => (a j, b j)) hcard
  simp only [Prod.mk.injEq] at hab
  have := h j k hjk
  rw [hab.1, hab.2, five_y j, five_y k] at this
  unfold AtLeast at this
  have := five_x j
  have := five_x k
  push_cast at *
  omega

/-- The decision problem accepts the encoding of `row [0, 5] 1`. -/
example : mapLabelingFourPositionDec (bitEncode (row [0, 5] 1)) = true := by
  have hw : WellFormed (row [0, 5] 1) := by unfold WellFormed points; decide
  simp [mapLabelingFourPositionDec, bitDecode_bitEncode, hw, two_feasible]

/-- It rejects the encoding of the well-formed instance `row [0, 1, 2, 3, 4] 10`. -/
example : WellFormed (row [0, 1, 2, 3, 4] 10) ∧
    mapLabelingFourPositionDec (bitEncode (row [0, 1, 2, 3, 4] 10)) = false := by
  refine ⟨by unfold WellFormed points; decide, ?_⟩
  simp [mapLabelingFourPositionDec, bitDecode_bitEncode, five_infeasible]

/-- Convention: `(1, 1)` and `(0, 0)` both encode `0`, so the two listed points coincide. Opposite
corners still separate their labels, so the feasibility predicate alone accepts the instance;
`WellFormed` rejects it. -/
example : MapLabelingFourPositionFeasible ([((1, 1), (0, 0)), ((0, 0), (0, 0))], 1, 1) ∧
    ¬ WellFormed
      (([((1, 1), (0, 0)), ((0, 0), (0, 0))], 1, 1) : MapLabelingFourPositionInstance) ∧
    mapLabelingFourPositionDec (bitEncode
      (([((1, 1), (0, 0)), ((0, 0), (0, 0))], 1, 1) : MapLabelingFourPositionInstance)) =
      false := by
  have hw : ¬ WellFormed
      (([((1, 1), (0, 0)), ((0, 0), (0, 0))], 1, 1) : MapLabelingFourPositionInstance) := by
    unfold WellFormed points; decide
  refine ⟨⟨![0, 1], fun _ => 0, by unfold AtLeast points; decide⟩, hw, ?_⟩
  simp [mapLabelingFourPositionDec, bitDecode_bitEncode, hw]

/-- Malformed: `σ = 0 / 1`. -/
example : ¬ WellFormed (row [0] 0) := by unfold WellFormed points; decide

/-- Convention: `(p, q)` stands for the integer `p - q`. -/
example : toInt (2, 5) = -3 := by decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : mapLabelingFourPositionDec [true] = false := by
  have h : bitDecode (α := MapLabelingFourPositionInstance) [true] = none := rfl
  simp [mapLabelingFourPositionDec, h]

end MetaMathlibExt.Complexity.NPComplete.MapLabelingFourPosition
