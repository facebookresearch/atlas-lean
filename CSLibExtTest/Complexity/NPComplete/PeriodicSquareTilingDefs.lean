/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PeriodicSquareTilingDefs

namespace MetaMathlibExt.Complexity.NPComplete.PeriodicSquareTiling

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.SquareTiling (SquareTilingInstance)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : SquareTilingInstance) :
    periodicSquareTilingDec (bitEncode i) = true ↔
      SquareTiling.WellFormed i ∧ PeriodicSquareTilingFeasible i := by
  simp [periodicSquareTilingDec, bitDecode_bitEncode]

/-- One color `0`, the one tile with all sides `0`, and side `N`. -/
private abbrev mono (N : ℕ) : SquareTilingInstance := ([0], [(0, 0, 0, 0)], N)

/-- Colors `0`, `1`, the one tile with all sides `0`, and side `2`: the constant tiling has
period `1 < 2`. -/
example : periodicSquareTilingDec
    (bitEncode (([0, 1], [(0, 0, 0, 0)], 2) : SquareTilingInstance)) = true := by
  apply (dec_bitEncode _).2
  refine ⟨by unfold SquareTiling.WellFormed; decide, 1, by decide, by decide,
    fun _ _ => (0, 0, 0, 0), fun _ _ => by simp, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => ⟨rfl, rfl⟩⟩

/-- The only tile, `(0, 0, 1, 1)`, has right color `0` but left color `1`, so no two tiles fit
side by side and the plane has no tiling at all. -/
example : periodicSquareTilingDec
    (bitEncode (([0, 1], [(0, 0, 1, 1)], 2) : SquareTilingInstance)) = false := by
  have hf : ¬ PeriodicSquareTilingFeasible
      (([0, 1], [(0, 0, 1, 1)], 2) : SquareTilingInstance) := by
    rintro ⟨p, -, -, f, hT, hH, -, -⟩
    have h0 := hT 0 0
    have h1 := hT 1 0
    have hh := hH 0 0
    simp only [zero_add] at hh
    simp only [List.mem_singleton] at h0 h1
    rw [h0, h1] at hh
    simp at hh
  cases hd : periodicSquareTilingDec
      (bitEncode (([0, 1], [(0, 0, 1, 1)], 2) : SquareTilingInstance))
  · rfl
  · exact absurd ((dec_bitEncode _).1 hd).2 hf

/-- The instance with the misfitting tile is well formed. -/
example : SquareTiling.WellFormed (([0, 1], [(0, 0, 1, 1)], 2) : SquareTilingInstance) := by
  unfold SquareTiling.WellFormed; decide

/-- The period is bounded by `N`: with `N = 1` no period `0 < p < 1` exists, so even the
constant tiling does not count, in a well-formed instance. -/
example : SquareTiling.WellFormed (mono 1) ∧ ¬ PeriodicSquareTilingFeasible (mono 1) :=
  ⟨by unfold SquareTiling.WellFormed; decide, fun ⟨p, hp, hpN, _⟩ => by
    change p < 1 at hpN
    omega⟩

/-- Malformed: side `2` with only one color. The constant tiling has period `1`, so the
feasibility predicate alone accepts the instance; `N ≤ |C|` rejects it. -/
example : PeriodicSquareTilingFeasible (([0], [(0, 0, 0, 0)], 2) : SquareTilingInstance) ∧
    ¬ SquareTiling.WellFormed (([0], [(0, 0, 0, 0)], 2) : SquareTilingInstance) :=
  ⟨⟨1, by decide, by decide, fun _ _ => (0, 0, 0, 0), fun _ _ => by simp, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩, by unfold SquareTiling.WellFormed; decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : periodicSquareTilingDec [true] = false := by
  have h : bitDecode (α := SquareTilingInstance) [true] = none := rfl
  simp [periodicSquareTilingDec, h]

end MetaMathlibExt.Complexity.NPComplete.PeriodicSquareTiling
