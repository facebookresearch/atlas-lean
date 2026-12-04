/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.BlockExchangeWindows

/-! # Tests for exchanging blocks with equal borders

`windows` is tested directly on concrete words, with positive and negative values, and the two
exchange theorems are tested on concrete words whose window lists are permutations of each other
without being equal. A word whose repeated factor is shorter than `L - 1` shows that the
hypothesis on the factor cannot be dropped. -/

@[expose] public section

namespace MetaMathlibExt

/-! ### `windows` -/

-- The windows of length two of `[0, 1, 2, 3]` are its three consecutive pairs.
example : windows 2 [0, 1, 2, 3] = [[0, 1], [1, 2], [2, 3]] := by decide

-- Overlapping windows are listed with multiplicity, in order of position.
example : windows 2 [0, 1, 0, 1] = [[0, 1], [1, 0], [0, 1]] := by decide

-- The windows overlap: dropping the middle one is not the window list.
example : windows 2 [0, 1, 2, 3] ≠ [[0, 1], [2, 3]] := by decide

-- A word shorter than the window length has no window, and a word of exactly that length has
-- itself as its only window.
example : windows 5 [0, 1, 2] = [] := by decide

example : windows 3 [0, 1, 2] = [[0, 1, 2]] := by decide

-- Windows of length one are the letters, and `windows 0` repeats the empty word.
example : windows 1 [7, 8] = [[7], [8]] := by decide

example : windows 0 ([7, 8] : List ℕ) = [[], [], []] := by decide

/-! ### `length_windows` -/

example : (windows 2 [0, 1, 2, 3]).length = 4 + 1 - 2 := length_windows 2 [0, 1, 2, 3]

example : (windows 7 [0, 1, 2]).length = 0 := by
  rw [length_windows]
  decide

/-! ### `windows_exchange_interleaved` -/

-- `[0] ++ [1,1] ++ [3] ++ [2,2] ++ [4] ++ [1,1] ++ [5] ++ [2,2] ++ [6]` has the interleaved
-- repeated factors `[1,1]` and `[2,2]`; exchanging the gaps `[3]` and `[5]` keeps every window
-- of length three.
example : (windows 3 [0, 1, 1, 3, 2, 2, 4, 1, 1, 5, 2, 2, 6]).Perm
    (windows 3 [0, 1, 1, 5, 2, 2, 4, 1, 1, 3, 2, 2, 6]) :=
  windows_exchange_interleaved (L := 3) (A := [1, 1]) (B := [2, 2]) (by decide) (by decide)
    (by decide) [0] [3] [4] [5] [6]

-- The exchange is not the identity on the window list: the two lists differ as lists, so the
-- permutation above has content.
example : windows 3 [0, 1, 1, 3, 2, 2, 4, 1, 1, 5, 2, 2, 6] ≠
    windows 3 [0, 1, 1, 5, 2, 2, 4, 1, 1, 3, 2, 2, 6] := by decide

-- Windows of length four already reach across the factor `[1,1]`, and the exchanged word then
-- has different windows: the hypothesis `L - 1 ≤ |A|` cannot be dropped.
example : ¬ (windows 4 [0, 1, 1, 3, 2, 2, 4, 1, 1, 5, 2, 2, 6]).Perm
    (windows 4 [0, 1, 1, 5, 2, 2, 4, 1, 1, 3, 2, 2, 6]) := by decide

-- Gaps and flanks may be empty and may be shorter than `L - 1`.
example : (windows 3 [1, 1, 2, 2, 1, 1, 5, 2, 2]).Perm (windows 3 [1, 1, 5, 2, 2, 1, 1, 2, 2]) :=
  windows_exchange_interleaved (L := 3) (A := [1, 1]) (B := [2, 2]) (by decide) (by decide)
    (by decide) [] [] [] [5] []

/-! ### `windows_exchange_triple` -/

-- `[0] ++ [1,1] ++ [2] ++ [1,1] ++ [3] ++ [1,1] ++ [4]` has three copies of `[1,1]`; exchanging
-- the gaps `[2]` and `[3]` keeps every window of length three.
example : (windows 3 [0, 1, 1, 2, 1, 1, 3, 1, 1, 4]).Perm
    (windows 3 [0, 1, 1, 3, 1, 1, 2, 1, 1, 4]) :=
  windows_exchange_triple (L := 3) (A := [1, 1]) (by decide) (by decide) [0] [2] [3] [4]

example : windows 3 [0, 1, 1, 2, 1, 1, 3, 1, 1, 4] ≠ windows 3 [0, 1, 1, 3, 1, 1, 2, 1, 1, 4] := by
  decide

-- Windows of length four reach across the factor `[1,1]`, and the exchanged word then has
-- different windows.
example : ¬ (windows 4 [0, 1, 1, 2, 1, 1, 3, 1, 1, 4]).Perm
    (windows 4 [0, 1, 1, 3, 1, 1, 2, 1, 1, 4]) := by decide

end MetaMathlibExt

end
