/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BallSortPuzzleDefs

namespace MetaMathlibExt.Complexity.NPComplete.BallSortPuzzle

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : BallSortPuzzleInstance) :
    ballSortPuzzleDec (bitEncode i) = true ↔ WellFormed i ∧ BallSortPuzzleFeasible i := by
  simp [ballSortPuzzleDec, bitDecode_bitEncode]

/-- One full bin of capacity `1` holding color `0`, and no empty bin. -/
private abbrev sorted1 : BallSortPuzzleInstance := (1, 0, [[0]])

/-- One full bin of capacity `2` holding colors `0` and `1`, and no empty bin. -/
private abbrev mixed : BallSortPuzzleInstance := (2, 0, [[0, 1]])

/-- With one bin no ball can move: a move needs two different bins. -/
private theorem one_bin_stuck {h : ℕ} {s s' : List (List ℕ)} (hs : s.length = 1)
    (hm : BallMove h s s') : False := by
  obtain ⟨b₁, b₂, hne, -⟩ := hm
  exact hne (Fin.ext (by have := b₁.isLt; have := b₂.isLt; omega))

/-- The bin `01` cannot be sorted: no move is possible, and it is not one color. -/
private theorem mixed_not_feasible : ¬ BallSortPuzzleFeasible mixed := by
  rintro ⟨s, hreach, hsort⟩
  have hs : s = initial mixed := by
    clear hsort
    induction hreach with
    | refl => rfl
    | tail _ hm ih => exact (one_bin_stuck (by rw [ih]; simp [initial]) hm).elim
  subst hs
  rcases hsort [0, 1] (by simp [initial]) with h | ⟨c, h⟩
  · simp at h
  · simp [List.replicate] at h
    omega

/-- The decision problem accepts the sorted bin `0`. -/
example : ballSortPuzzleDec (bitEncode sorted1) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, initial sorted1, .refl,
    fun bin hb => Or.inr ⟨0, by simpa [initial] using hb⟩⟩

/-- It rejects the full bin `01` with no empty bin, a well-formed instance. -/
example : WellFormed mixed ∧ ballSortPuzzleDec (bitEncode mixed) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [ballSortPuzzleDec, bitDecode_bitEncode, mixed_not_feasible]⟩

/-- It rejects a malformed feasible instance: an empty given bin is already sorted, and only the
requirement that given bins be full rejects it. -/
example : BallSortPuzzleFeasible ((2, 0, [[]]) : BallSortPuzzleInstance) ∧
    ballSortPuzzleDec (bitEncode ((2, 0, [[]]) : BallSortPuzzleInstance)) = false := by
  have hw : ¬ WellFormed ((2, 0, [[]]) : BallSortPuzzleInstance) := by unfold WellFormed; decide
  exact ⟨⟨_, .refl, fun bin hb => Or.inl (by simpa [initial] using hb)⟩, by
    simp [ballSortPuzzleDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : ballSortPuzzleDec [true] = false := by
  have h : bitDecode (α := BallSortPuzzleInstance) [true] = none := rfl
  simp [ballSortPuzzleDec, h]

end MetaMathlibExt.Complexity.NPComplete.BallSortPuzzle
