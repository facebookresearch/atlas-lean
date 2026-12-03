/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Alignment.MyersBitVector
public meta import CSLibExt.Bioinformatics.Alignment.MyersBitVector
import CSLibExt.Algorithms.Lean.DynamicProgramming.EditDistance.Algorithm
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.EditDistance.Algorithm

/-!
# Tests for Myers' bit-vector algorithm

Executed fixtures, each a `#guard` that fails the build on a disagreement:

* the matrix of Myers (1999), Figure 1 (`P = match`, `T = remachine`): its column `C₆` and its
  last row;
* `dp` against what it computes, `C[i, j] = min_g d(P[1..i], T[g..j])`, the least unit-cost edit
  distance (`editDistance`) between the first `i` pattern characters and a substring of the text
  ending at position `j`: every entry `i ≤ |P|`, `j ≤ |T|`, for all words `P` of length at most `3`
  and `T` of length at most `4` over `{A, C}`;
* the match masks of a few characters;
* the positions `myersMatches` reports on Figure 1's example for thresholds `0` to `3`; their
  agreement with the positions `1 ≤ j ≤ |T|` with `dp P T |P| j ≤ k`, for all words `P` of length
  at most `3` and `T` of length at most `5` over `{A, C}` and all thresholds `-1` to `4`; and with
  the positions where the least edit distance of the whole pattern to a substring ending there is
  at most `k`, for patterns of lengths `1` to `8` over `{A, C, G, T}` against a text of length
  `32` and all thresholds `0` to `8`.

An `example` checks that `myersMatches_eq` states the agreement with `dpMatches` for every
nonempty pattern.
-/

namespace Cslib.Bioinformatics.Alignment.MyersBitVectorTests

open Cslib.Algorithms.Lean Cslib.Bioinformatics.Alignment.MyersBitVector

-- Myers (1999), Figure 1: the column `C₆` and the last row of the matrix.
#guard (List.range 6).map (fun i ↦ dp "match".toList "remachine".toList i 6) = [0, 1, 2, 2, 2, 1]
#guard (List.range 10).map (dp "match".toList "remachine".toList 5) =
  [5, 5, 5, 4, 3, 2, 1, 2, 3, 4]

/-- All words over `{A, C}` of length at most `n`. -/
def words : ℕ → List (List Char)
  | 0 => [[]]
  | n + 1 => [] :: (words n).flatMap fun w ↦ ['A' :: w, 'C' :: w]

#guard (words 3).length = 15
#guard (words 5).length = 63

/-- The least unit-cost edit distance between the first `i` characters of `P` and a substring of
`T` ending at position `j`, the substrings starting at positions `1` to `j + 1`. -/
def leastDistance (P T : List Char) (i j : ℕ) : ℕ :=
  (List.range (j + 1)).foldl
    (fun acc g ↦ min acc (editDistance (P.take i) ((T.take j).drop g)).ret.distance) i

#guard (words 3).all fun P ↦ (words 4).all fun T ↦
  (List.range (P.length + 1)).all fun i ↦ (List.range (T.length + 1)).all fun j ↦
    dp P T i j == leastDistance P T i j

#guard eqMask "match".toList 'a' = 2
#guard eqMask "abab".toList 'a' = 5
#guard eqMask "abab".toList 'b' = 10
#guard eqMask "abab".toList 'c' = 0

#guard myersMatches "match".toList "remachine".toList 0 = []
#guard myersMatches "match".toList "remachine".toList 1 = [6]
#guard myersMatches "match".toList "remachine".toList 2 = [5, 6, 7]
#guard myersMatches "match".toList "remachine".toList 3 = [4, 5, 6, 7, 8]

/-- The positions `1 ≤ j ≤ |T|` with `dp P T |P| j ≤ k`. -/
def dpMatches (P T : List Char) (k : ℤ) : List ℕ :=
  (List.range' 1 T.length).filter fun j ↦ (dp P T P.length j : ℤ) ≤ k

#guard (words 3).all fun P ↦ (words 5).all fun T ↦
  ((List.range 6).map fun k ↦ (k : ℤ) - 1).all fun k ↦ myersMatches P T k == dpMatches P T k

example (P T : List Char) (hP : P ≠ []) (k : ℤ) : myersMatches P T k = dpMatches P T k :=
  myersMatches_eq hP T k

/-- The positions `1 ≤ j ≤ |T|` where the least edit distance between `P` and a substring of `T`
ending at `j` is at most `k`. -/
def distanceMatches (P T : List Char) (k : ℤ) : List ℕ :=
  (List.range' 1 T.length).filter fun j ↦ (leastDistance P T P.length j : ℤ) ≤ k

#guard (List.range' 1 8).all fun m ↦ (List.range 9).all fun k ↦
  myersMatches ("GATTACCA".toList.take m) "TTGACCATGATAACCAGATTTACAGGATTACA".toList k ==
    distanceMatches ("GATTACCA".toList.take m) "TTGACCATGATAACCAGATTTACAGGATTACA".toList k

end Cslib.Bioinformatics.Alignment.MyersBitVectorTests
