/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.DiagonalSequencesCardDiagonalClassOfTruncate

/-!
# Tests for truncating the staircase of a diagonal sequence

Concrete instances of `MetaMathlibExt.card_diagonalClassOf_truncate` with the normal forms
and sizes computed explicitly.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.DiagonalSequencesCardDiagonalClassOfTruncate

open MetaMathlibExt
open Finset

private abbrev sA (k : ℕ) : ℕ := [0, 2, 0, 0].getD k 0

private abbrev sB (k : ℕ) : ℕ := [0, 1, 3, 0, 0].getD k 0

-- Staircase height 3 truncated to height 1 with two trailing ones.
example : diagonalNormalForm 3 sA = [1, 2, 3, 1, 1] := by
  decide

example : diagonalNormalForm 1 sA = [1, 1, 1] := by
  decide

example : 3 * (3 + 1) / 2 + ∑ j ∈ Icc 1 3, j * sA j = 8 := by
  decide

example : 1 * (1 + 1) / 2 + ∑ j ∈ Icc 1 1, j * sA j = 3 := by
  decide

example : (diagonalClassOf 8 (diagonalOfList [1, 2, 3, 1, 1])).card =
    (diagonalClassOf 3 (diagonalOfList [1, 1, 1])).card := by
  have h := card_diagonalClassOf_truncate 3 1 sA (by decide) (by decide) (by decide)
    (by decide)
  have hNF3 : diagonalNormalForm 3 sA = [1, 2, 3, 1, 1] := by decide
  have hNF1 : diagonalNormalForm 1 sA = [1, 1, 1] := by decide
  have hn8 : 3 * (3 + 1) / 2 + ∑ j ∈ Icc 1 3, j * sA j = 8 := by decide
  have hn3 : 1 * (1 + 1) / 2 + ∑ j ∈ Icc 1 1, j * sA j = 3 := by decide
  rw [hNF3, hNF1, hn8, hn3] at h
  exact h

-- Staircase height 4 truncated to height 2 with a nonzero multiplicity below.
example : diagonalNormalForm 4 sB = [1, 2, 3, 4, 2, 2, 2, 1] := by
  decide

example : diagonalNormalForm 2 sB = [1, 2, 2, 2, 2, 1] := by
  decide

example : 4 * (4 + 1) / 2 + ∑ j ∈ Icc 1 4, j * sB j = 17 := by
  decide

example : 2 * (2 + 1) / 2 + ∑ j ∈ Icc 1 2, j * sB j = 10 := by
  decide

example : (diagonalClassOf 17 (diagonalOfList [1, 2, 3, 4, 2, 2, 2, 1])).card =
    (diagonalClassOf 10 (diagonalOfList [1, 2, 2, 2, 2, 1])).card := by
  have h := card_diagonalClassOf_truncate 4 2 sB (by decide) (by decide) (by decide)
    (by decide)
  have hNF4 : diagonalNormalForm 4 sB = [1, 2, 3, 4, 2, 2, 2, 1] := by decide
  have hNF2 : diagonalNormalForm 2 sB = [1, 2, 2, 2, 2, 1] := by decide
  have hn17 : 4 * (4 + 1) / 2 + ∑ j ∈ Icc 1 4, j * sB j = 17 := by decide
  have hn10 : 2 * (2 + 1) / 2 + ∑ j ∈ Icc 1 2, j * sB j = 10 := by decide
  rw [hNF4, hNF2, hn17, hn10] at h
  exact h

end MathlibExtTest.Combinatorics.Enumerative.Partition.DiagonalSequencesCardDiagonalClassOfTruncate
