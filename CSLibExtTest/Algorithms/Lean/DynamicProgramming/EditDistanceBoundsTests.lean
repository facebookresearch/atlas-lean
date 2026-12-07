/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.EditDistance.Bounds
import all CSLibExt.Algorithms.Lean.DynamicProgramming.EditDistance.Algorithm

/-!
# Edit-distance bound tests

Closed checks of `EditDistance.Bounds` on short lists of natural numbers, with each distance
evaluated by `decide`: the length bounds, attained by `d([0, 1], []) = 2` and
`d([1], [0, 0, 1]) = 2`; subadditivity, attained by `[0] ++ [1]` against `[1] ++ [0]` and strict
for `[0] ++ [1]` against `[1] ++ []`; the last elements of `[0, 1]` and `[1, 0]` deleted, which
lowers the distance from `2` to `1`; prefixes of equal-length lists, and the pair `[0, 1, 2]`,
`[1, 2]` of unequal lengths whose prefixes of length `2` are farther apart than the lists; and
windows of `[0, 1, 2, 3, 4]`, where the shift bound `2 |i - j|` is attained for starts `0` and
`1` and strict for starts `0` and `2`. Generic checks instantiate each bound.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.EditDistanceBoundsTests

open Cslib.Algorithms.Lean

/-! ### Length bounds -/

example : (editDistance ([0, 1] : List ℕ) []).ret.distance = 2 := by decide

example : (editDistance ([1] : List ℕ) [0, 0, 1]).ret.distance = 2 := by decide

example : (editDistance ([0, 1] : List ℕ) [1, 0]).ret.distance = 2 := by decide

example (x y : List Char) : y.length ≤ x.length + (editDistance x y).ret.distance :=
  length_le_length_add_editDistance x y

example (x y : List Char) : (editDistance x y).ret.distance ≤ x.length + y.length :=
  editDistance_le_length_add_length x y

/-! ### Subadditivity -/

example : (editDistance ([0] ++ [1] : List ℕ) ([1] ++ [0])).ret.distance =
    (editDistance ([0] : List ℕ) [1]).ret.distance +
      (editDistance ([1] : List ℕ) [0]).ret.distance := by decide

example : (editDistance ([0] ++ [1] : List ℕ) ([1] ++ [])).ret.distance <
    (editDistance ([0] : List ℕ) [1]).ret.distance +
      (editDistance ([1] : List ℕ) []).ret.distance := by decide

example (x₁ x₂ y₁ y₂ : List Char) :
    (editDistance (x₁ ++ x₂) (y₁ ++ y₂)).ret.distance ≤
      (editDistance x₁ y₁).ret.distance + (editDistance x₂ y₂).ret.distance :=
  editDistance_append_le x₁ x₂ y₁ y₂

/-! ### Last elements and prefixes -/

example :
    (editDistance ([0, 1] : List ℕ).dropLast ([1, 0] : List ℕ).dropLast).ret.distance = 1 := by
  decide

example (x y : List Char) :
    (editDistance x.dropLast y.dropLast).ret.distance ≤ (editDistance x y).ret.distance :=
  editDistance_dropLast_le x y

example : (editDistance (([0, 1, 2] : List ℕ).take 2) (([1, 2, 0] : List ℕ).take 2)).ret.distance =
    2 := by decide

example : (editDistance ([0, 1, 2] : List ℕ) [1, 2, 0]).ret.distance = 2 := by decide

example : (editDistance (([0, 1, 2] : List ℕ).take 2) (([1, 2, 0] : List ℕ).take 2)).ret.distance ≤
    (editDistance ([0, 1, 2] : List ℕ) [1, 2, 0]).ret.distance :=
  editDistance_take_le (x := [0, 1, 2]) (y := [1, 2, 0]) rfl 2

/-- **Equal lengths are needed for prefixes.** The lists `[0, 1, 2]` and `[1, 2]` are at edit
distance `1`, but their prefixes of length `2`, `[0, 1]` and `[1, 2]`, are at edit distance `2`:
`editDistance_take_le` fails without its hypothesis that the two lists have equal lengths.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 4.3, inequality (3), and Appendix A (its use in the proof of
Lemma 4.2, for words of equal length). -/
theorem editDistance_take_lt_of_length_ne :
    (editDistance ([0, 1, 2] : List ℕ) [1, 2]).ret.distance <
      (editDistance (([0, 1, 2] : List ℕ).take 2) (([1, 2] : List ℕ).take 2)).ret.distance := by
  decide

/-! ### Windows -/

example : ([0, 1, 2, 3, 4] : List ℕ).extract 1 (1 + 3) = [1, 2, 3] := by decide

example : ([0, 1, 2, 3, 4] : List ℕ).extract 3 (3 + 3) = [3, 4] := by decide

/-- **The window bound is attained.** The windows `[0, 1, 2]` and `[1, 2, 3]` of length `3` of
`[0, 1, 2, 3, 4]`, starting at `0` and `1`, are at edit distance exactly `2`, which is
`2 * Nat.dist 0 1`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 4.1, Corollary 4.4(a) (the distance is exactly `2 |i - j|` for
small shifts in a random word). -/
theorem editDistance_extract_zero_one :
    (editDistance (([0, 1, 2, 3, 4] : List ℕ).extract 0 (0 + 3))
      (([0, 1, 2, 3, 4] : List ℕ).extract 1 (1 + 3))).ret.distance = 2 := by
  decide

example : (editDistance (([0, 1, 2, 3, 4] : List ℕ).extract 0 (0 + 3))
    (([0, 1, 2, 3, 4] : List ℕ).extract 2 (2 + 3))).ret.distance = 3 := by decide

example (x : List Char) (i j m : ℕ) :
    (editDistance (x.extract i (i + m)) (x.extract j (j + m))).ret.distance ≤
      2 * Nat.dist i j :=
  editDistance_extract_le x i j m

end Cslib.Algorithms.Lean.EditDistanceBoundsTests
