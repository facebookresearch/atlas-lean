/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.LongestRunSubsequence

/-!
# Tests for the longest run subsequence problem

Positive and negative examples for runs, run strings, contiguous occurrences, run subsequences,
the decision and optimization forms of LRS, the example of Dondi and Sikora, the kernelization
map and the bitstring decision problem. The string of Figure 1 of Dondi and Sikora,
`y₁ y₁ y₂ y₁ y₄ y₂ y₄ y₃ y₃`, is written with `yᵢ` as the number `i`.
-/

@[expose] public section

namespace CSLibExtTest.Bioinformatics.LongestRunSubsequence

open Cslib.Bioinformatics.LongestRunSubsequence
open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode_bitEncode)

/-! ### Runs -/

/-- The block `00` at positions `0, 1` of `0010` is a `0`-run. -/
example : IsRunAt [0, 0, 1, 0] 0 0 2 := by decide

/-- The single `0` at the last position of `0010` is a `0`-run that ends the string. -/
example : IsRunAt [0, 0, 1, 0] 0 3 4 := by decide

/-- The `1` at position `2` of `0010` is a `1`-run. -/
example : IsRunAt [0, 0, 1, 0] 1 2 3 := by decide

/-- Position `0` alone is not a `0`-run of `0010`: the block extends to the right. -/
example : ¬ IsRunAt [0, 0, 1, 0] 0 0 1 := by decide

/-- Position `1` alone is not a `0`-run of `0010`: the block extends to the left. -/
example : ¬ IsRunAt [0, 0, 1, 0] 0 1 2 := by decide

/-- Positions `2, 3` of `0010` do not all carry `1`. -/
example : ¬ IsRunAt [0, 0, 1, 0] 1 2 4 := by decide

/-- An empty block is not a run. -/
example : ¬ IsRunAt [0, 0, 1, 0] 0 2 2 := by decide

/-- A block that reaches past the end of the string is not a run. -/
example : ¬ IsRunAt [0, 0] 0 0 3 := by decide

/-! ### Run strings and contiguous occurrences -/

example : IsRunString [0, 0, 1, 1, 2] := by decide

example : IsRunString ([] : List ℕ) := by decide

/-- `010` has two `0`-runs. -/
example : ¬ IsRunString [0, 1, 0] := by decide

/-- The string `aaaabbb` is a run string. -/
example : IsRunString exampleSolution := by decide

/-- The string `abacaabbab` is not a run string. -/
example : ¬ IsRunString exampleString := by decide

example : OccurrencesContiguous [0, 0, 1, 1, 2] := by decide

example : ¬ OccurrencesContiguous [0, 1, 0] := by decide

example : ¬ OccurrencesContiguous [2, 0, 1, 1, 0] := by decide

/-! ### Run subsequences -/

/-- The longest run subsequence `y₁ y₁ y₁ y₄ y₄ y₃ y₃` of Figure 1 is a run subsequence. -/
example : IsRunSubseq [1, 1, 1, 4, 4, 3, 3] [1, 1, 2, 1, 4, 2, 4, 3, 3] := by decide

/-- A subsequence that is not a run string. -/
example : ¬ IsRunSubseq [1, 2, 1] [1, 1, 2, 1] := by decide

/-- A run string that is not a subsequence. -/
example : ¬ IsRunSubseq [3, 1] [1, 1, 2, 1, 4, 2, 4, 3, 3] := by decide

/-! ### Decision and optimization forms -/

/-- The string of Figure 1 has a run subsequence of length `7`. -/
example : HasRunSubseqOfLength [1, 1, 2, 1, 4, 2, 4, 3, 3] 7 := by decide +kernel

/-- The string of Figure 1 has no run subsequence of length `8`. -/
example : ¬ HasRunSubseqOfLength [1, 1, 2, 1, 4, 2, 4, 3, 3] 8 := by decide +kernel

example : HasRunSubseqOfLength ([] : List ℕ) 0 := by decide

example : ¬ HasRunSubseqOfLength ([] : List ℕ) 1 := by decide

/-- `y₁ y₁ y₁ y₄ y₄ y₃ y₃` is a longest run subsequence of the string of Figure 1. -/
example : IsLongestRunSubseq [1, 1, 1, 4, 4, 3, 3] [1, 1, 2, 1, 4, 2, 4, 3, 3] := by
  decide +kernel

/-- `y₁ y₁ y₂ y₂ y₄ y₃ y₃` is another longest run subsequence of the string of Figure 1. -/
example : IsLongestRunSubseq [1, 1, 2, 2, 4, 3, 3] [1, 1, 2, 1, 4, 2, 4, 3, 3] := by
  decide +kernel

/-- A run subsequence of length `6` of the string of Figure 1 is not longest. -/
example : ¬ IsLongestRunSubseq [1, 1, 1, 4, 4, 3] [1, 1, 2, 1, 4, 2, 4, 3, 3] := by
  decide +kernel

/-- The length forms agree on the string of Figure 1 at `k = 5`. -/
example : ∃ R, IsRunSubseq R [1, 1, 2, 1, 4, 2, 4, 3, 3] ∧ 5 ≤ R.length :=
  (hasRunSubseqOfLength_iff_exists_le _ 5).mp (by decide +kernel)

/-! ### The example of Dondi and Sikora -/

example : exampleString.length = 10 := rfl

example : exampleSolution.length = 7 := rfl

example : IsLongestRunSubseq exampleSolution exampleString :=
  exampleString_longestRunSubseq.1

/-- `aaaaab` (all five `a`s and one `b`) is a run subsequence of `abacaabbab` but not a longest
one. -/
example : IsRunSubseq ['a', 'a', 'a', 'a', 'a', 'b'] exampleString ∧
    ¬ IsLongestRunSubseq ['a', 'a', 'a', 'a', 'a', 'b'] exampleString :=
  ⟨by decide, fun h => absurd (exampleString_longestRunSubseq.2 _ h).1 (by decide)⟩

/-- A longest run subsequence of `abacaabbab` contains `a` four times out of five. -/
example (R : List Char) (hR : IsLongestRunSubseq R exampleString) : R.count 'a' = 4 := by
  rw [(exampleString_longestRunSubseq.2 R hR).1]
  decide

/-! ### The kernel -/

/-- `0` occurs twice in `010`, so the instance `(010, 2)` is mapped to `([], 0)`. -/
example : lrsKernel [0, 1, 0] 2 = ([], 0) := by decide

/-- `0120` has three distinct symbols, so the instance `(0120, 3)` is mapped to `([], 0)`. -/
example : lrsKernel [0, 1, 2, 0] 3 = ([], 0) := by decide

/-- `0` occurs three times in `000`, which has only one distinct symbol, so the frequency rule
alone maps the instance `(000, 3)` to `([], 0)`. -/
example : lrsKernel [0, 0, 0] 3 = ([], 0) := by decide

/-- In `0101` every symbol occurs twice and there are two distinct symbols, so the instance
`(0101, 3)` is kept. -/
example : lrsKernel [0, 1, 0, 1] 3 = ([0, 1, 0, 1], 3) := by decide

example : lrsKernel ([] : List ℕ) 0 = ([], 0) := by decide

example : HasRunSubseqOfLength [0, 1, 0, 0] 3 :=
  hasRunSubseqOfLength_of_le_count (a := 0) (by decide)

example : HasRunSubseqOfLength [0, 1, 2, 0] 3 :=
  hasRunSubseqOfLength_of_le_card_toFinset (by decide)

example : ([0, 1, 0, 1] : List ℕ).length < 3 ^ 2 :=
  length_lt_sq_of_count_lt (by decide) (by decide)

/-- In `01010` every symbol occurs fewer than four times and there are two distinct symbols, so
the instance `(01010, 4)` is kept; it has no run subsequence of length `4`. -/
example : lrsKernel [0, 1, 0, 1, 0] 4 = ([0, 1, 0, 1, 0], 4) ∧
    ¬ HasRunSubseqOfLength [0, 1, 0, 1, 0] 4 :=
  ⟨by decide, fun h => absurd ((lrsKernel_spec [0, 1, 0, 1, 0] 4).1.mp h) (by decide)⟩

/-- The kept instance `(0101, 3)` has the run subsequence `001` of length `3`. -/
example : HasRunSubseqOfLength (lrsKernel [0, 1, 0, 1] 3).1 (lrsKernel [0, 1, 0, 1] 3).2 :=
  (lrsKernel_spec [0, 1, 0, 1] 3).1.mp ⟨[0, 0, 1], by decide, rfl⟩

/-! ### The bitstring decision problem -/

/-- `010` has a run subsequence of length `2`. -/
example : lrsDec (bitEncode (([0, 1, 0] : List ℕ), 2)) = true := by
  simp only [lrsDec, bitDecode_bitEncode]
  decide

/-- `010` has no run subsequence of length `3`. -/
example : lrsDec (bitEncode (([0, 1, 0] : List ℕ), 3)) = false := by
  simp only [lrsDec, bitDecode_bitEncode]
  decide

/-- The empty bitstring does not decode to a pair and is rejected. -/
example : lrsDec [] = false := by decide

end CSLibExtTest.Bioinformatics.LongestRunSubsequence

end
