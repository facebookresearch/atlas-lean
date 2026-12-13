/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.AsymmetricTspDefs

namespace MetaMathlibExt.Complexity.NPComplete.AsymmetricTsp

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : AsymmetricTspInstance) :
    asymmetricTspDec (bitEncode i) = true ↔ WellFormed i ∧ AsymmetricTspFeasible i := by
  simp [asymmetricTspDec, bitDecode_bitEncode]

/-- Two cities, `0 → 1` costs `1` and `1 → 0` costs `2`; bound `B`. -/
private abbrev twoCities (B : ℕ) : AsymmetricTspInstance := (2, [[0, 1], [2, 0]], B)

/-- `TourLength` sums the weights along the closed tour, including the return edge, in the
tour's direction; the empty tour has length `0`, and a missing entry reads as `0`. -/
example : TourLength [[0, 1], [2, 0]] [0, 1] = 3 ∧ TourLength [[0, 1], [2, 0]] [1, 0] = 3 ∧
    TourLength [[0, 1, 4], [2, 0, 5], [6, 7, 0]] [0, 1, 2] = 12 ∧
    TourLength [[0, 1, 4], [2, 0, 5], [6, 7, 0]] [0, 2, 1] = 13 ∧
    TourLength [[0, 1], [2, 0]] [] = 0 ∧ TourLength [[0]] [0, 3] = 0 := by
  decide

/-- The two-city instance is well formed. -/
private theorem twoCities_wellFormed (B : ℕ) : WellFormed (twoCities B) :=
  ⟨by dsimp only; decide, rfl, by dsimp only; decide, by dsimp only; decide⟩

/-- The tour `0, 1` has length `1 + 2 = 3`. -/
private theorem twoCities_feasible : AsymmetricTspFeasible (twoCities 3) :=
  ⟨[0, 1], by decide, rfl, by decide, by decide⟩

/-- Both tours of two cities have length `3`, above the bound `2`. -/
private theorem twoCities_infeasible : ¬ AsymmetricTspFeasible (twoCities 2) := by
  rintro ⟨tour, hnd, hlen, hall, hB⟩
  rcases tour with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp at hlen
  have h0 := hall 0 (by decide)
  have h1 := hall 1 (by decide)
  have hab : a ≠ b := by simpa using hnd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1
  rcases (by omega : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    revert hB <;> decide

/-- The decision problem accepts the encoding of `twoCities 3`. -/
example : asymmetricTspDec (bitEncode (twoCities 3)) = true := by
  simp [asymmetricTspDec, bitDecode_bitEncode, twoCities_wellFormed, twoCities_feasible]

/-- It rejects the encoding of the well-formed instance `twoCities 2`. -/
example : WellFormed (twoCities 2) ∧ asymmetricTspDec (bitEncode (twoCities 2)) = false :=
  ⟨twoCities_wellFormed 2, by
    simp [asymmetricTspDec, bitDecode_bitEncode, twoCities_infeasible]⟩

/-- Malformed but feasible: a nonzero diagonal entry `5` makes the one-city tour cost `5`, within
the bound; the decision problem rejects the instance only through `WellFormed`. -/
example : AsymmetricTspFeasible (1, [[5]], 5) ∧
    asymmetricTspDec (bitEncode ((1, [[5]], 5) : AsymmetricTspInstance)) = false := by
  have hw : ¬ WellFormed ((1, [[5]], 5) : AsymmetricTspInstance) :=
    fun h => absurd (h.2.2.2 0 (by decide)) (by decide)
  exact ⟨⟨[0], by decide, rfl, by decide, by decide⟩,
    by simp [asymmetricTspDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: no cities, a missing row, or a short row. -/
example : ¬ WellFormed ((0, [], 0) : AsymmetricTspInstance) ∧
    ¬ WellFormed ((2, [[0, 1]], 0) : AsymmetricTspInstance) ∧
    ¬ WellFormed ((2, [[0, 1], [0]], 0) : AsymmetricTspInstance) := by
  unfold WellFormed; decide

/-- A tour must list every city once: a repeated city or a missing city is not a tour. -/
example : ¬ (([0, 0] : List ℕ).Nodup) ∧ ¬ (∀ v < 2, v ∈ ([0] : List ℕ)) := by decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : asymmetricTspDec [true] = false := by
  have h : bitDecode (α := AsymmetricTspInstance) [true] = none := rfl
  simp [asymmetricTspDec, h]

end MetaMathlibExt.Complexity.NPComplete.AsymmetricTsp
