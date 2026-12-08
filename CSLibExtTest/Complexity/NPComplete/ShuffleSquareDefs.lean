/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ShuffleSquareDefs

namespace MetaMathlibExt.Complexity.NPComplete.ShuffleSquare

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : ShuffleSquareInstance) :
    shuffleSquareDec (bitEncode i) = true ↔ WellFormed i ∧ ShuffleSquareFeasible i := by
  simp [shuffleSquareDec, bitDecode_bitEncode]

/-- The word `7 7` is a shuffle of two copies of the one-letter word `7`. -/
example : shuffleSquareDec (bitEncode ([7, 7] : ShuffleSquareInstance)) = true := by
  apply (dec_bitEncode _).2
  exact ⟨trivial, [7], .left 7 (.right 7 .nil)⟩

/-- The word `7 7` is a shuffle of two copies of the one-letter word `7`. -/
example : shuffleSquareDec (bitEncode ([7, 7] : ShuffleSquareInstance)) = true := by
  apply (dec_bitEncode _).2
  exact ⟨trivial, [7], .left 7 (.right 7 .nil)⟩

/-- A shuffle of `u` and `v` has length `|u| + |v|`. -/
private theorem isShuffle_length {u v w : List ℕ} (h : Cslib.Language.IsShuffle u v w) :
    w.length = u.length + v.length := by
  induction h with
  | nil => rfl
  | left _ _ ih => simp [ih]; omega
  | right _ _ ih => simp [ih]; omega

/-- A shuffle square has even length, so the one-letter word `7` is not one. -/
private theorem seven_infeasible : ¬ ShuffleSquareFeasible ([7] : ShuffleSquareInstance) := by
  rintro ⟨u, h⟩
  have := isShuffle_length h
  simp at this
  omega

/-- The decision problem rejects `7`. -/
example : shuffleSquareDec (bitEncode ([7] : ShuffleSquareInstance)) = false := by
  cases hd : shuffleSquareDec (bitEncode ([7] : ShuffleSquareInstance))
  · rfl
  · exact absurd ((dec_bitEncode _).1 hd).2 seven_infeasible

/-- A shuffle square need not be a concatenation square: `1 1 2 2` interleaves two copies of
`1 2`, though its halves `1 1` and `2 2` differ. -/
example : ShuffleSquareFeasible ([1, 1, 2, 2] : ShuffleSquareInstance) :=
  ⟨[1, 2], .left 1 (.right 1 (.left 2 (.right 2 .nil)))⟩

/-- Every word is a well-formed instance, including the empty word, which is the square of the
empty word. -/
example : shuffleSquareDec (bitEncode ([] : ShuffleSquareInstance)) = true :=
  (dec_bitEncode _).2 ⟨trivial, [], .nil⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : shuffleSquareDec [true] = false := by
  have h : bitDecode (α := ShuffleSquareInstance) [true] = none := rfl
  simp [shuffleSquareDec, h]

end MetaMathlibExt.Complexity.NPComplete.ShuffleSquare
