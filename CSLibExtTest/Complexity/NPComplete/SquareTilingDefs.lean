/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SquareTilingDefs

namespace MetaMathlibExt.Complexity.NPComplete.SquareTiling

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : SquareTilingInstance) :
    squareTilingDec (bitEncode i) = true ↔ WellFormed i ∧ SquareTilingFeasible i := by
  simp [squareTilingDec, bitDecode_bitEncode]

/-- Colors `0`, `1`, the one tile with all sides `0`, and side `2`: the constant tiling fits. -/
example : squareTilingDec (bitEncode (([0, 1], [(0, 0, 0, 0)], 2) : SquareTilingInstance)) =
    true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, fun _ _ => (0, 0, 0, 0),
    fun _ _ _ _ => by simp, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- The only tile, `(0, 0, 1, 1)`, has right color `0` but left color `1`, so the two tiles of
the bottom row cannot meet. -/
private theorem misfit_infeasible :
    ¬ SquareTilingFeasible (([0, 1], [(0, 0, 1, 1)], 2) : SquareTilingInstance) := by
  rintro ⟨f, hT, hH, -⟩
  have h0 := hT 0 (by decide) 0 (by decide)
  have h1 := hT 1 (by decide) 0 (by decide)
  have hh := hH 0 0 (by decide) (by decide)
  simp only [List.mem_singleton] at h0 h1
  simp only [zero_add] at hh
  rw [h0, h1] at hh
  simp at hh

/-- The decision problem rejects the misfitting tile with side `2`, a well-formed instance. -/
example : WellFormed (([0, 1], [(0, 0, 1, 1)], 2) : SquareTilingInstance) ∧
    squareTilingDec (bitEncode (([0, 1], [(0, 0, 1, 1)], 2) : SquareTilingInstance)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  cases hd : squareTilingDec (bitEncode (([0, 1], [(0, 0, 1, 1)], 2) : SquareTilingInstance))
  · rfl
  · exact absurd ((dec_bitEncode _).1 hd).2 misfit_infeasible

/-- Only adjacent positions inside the square are constrained: with side `1` the misfitting tile
tiles the square alone. -/
example : SquareTilingFeasible (([0, 1], [(0, 0, 1, 1)], 1) : SquareTilingInstance) :=
  ⟨fun _ _ => (0, 0, 1, 1), fun _ _ _ _ => by simp,
    fun _ _ h _ => absurd (show _ < 1 from h) (by omega),
    fun _ _ _ h => absurd (show _ < 1 from h) (by omega)⟩

/-- Malformed: side `2` with one color. The constant tiling fits, so the feasibility predicate
alone accepts the instance; `N ≤ |C|` rejects it. -/
example : SquareTilingFeasible (([0], [(0, 0, 0, 0)], 2) : SquareTilingInstance) ∧
    ¬ WellFormed (([0], [(0, 0, 0, 0)], 2) : SquareTilingInstance) :=
  ⟨⟨fun _ _ => (0, 0, 0, 0), fun _ _ _ _ => by simp, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩,
    by unfold WellFormed; decide⟩

/-- Malformed: a tile color outside `C`, and side `0`. -/
example : ¬ WellFormed (([0], [(0, 0, 0, 7)], 1) : SquareTilingInstance) ∧
    ¬ WellFormed (([0], [(0, 0, 0, 0)], 0) : SquareTilingInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : squareTilingDec [true] = false := by
  have h : bitDecode (α := SquareTilingInstance) [true] = none := rfl
  simp [squareTilingDec, h]

end MetaMathlibExt.Complexity.NPComplete.SquareTiling
