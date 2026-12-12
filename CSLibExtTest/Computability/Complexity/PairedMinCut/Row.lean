/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PairedMinCut.Row

open MetaMathlibExt.TM2Program
open CSLibExt.Complexity.NPComplete.PairedMinCut.Row

-- The empty prefix retains both raw input and output suffixes and all counters.
example : ∃ flag, RunLe prog 1
    ⟨some .head, true, st 4 5 9 [true, false] 1 3 0 7 [false, true]⟩
    ⟨some .done, flag, st 4 5 9 [true, false] 1 3 0 7 [false, true]⟩ := by
  simpa [row] using run 4 5 9 1 3 7 [] [true, false] [false, true] true

-- A false bit consumes one column but no auxiliary index or output frame.
example : ∃ flag, RunLe prog 7405
    ⟨some .head, false, st 0 0 0 [false, true] 0 0 1 0 [false]⟩
    ⟨some .done, flag, st 0 0 0 [true] 0 1 0 0 [false]⟩ := by
  simpa [row] using run 0 0 0 0 0 0 [false] [true] [false] false

-- A true bit emits the four weighted frames before the prior output and decrements the index.
example : ∃ flag, RunLe prog 58405
    ⟨some .head, false, st 2 3 7 [true, false] 0 1 1 4 [true]⟩
    ⟨some .done, flag, st 2 3 7 [false] 0 2 0 3 (block 2 3 7 0 1 3 ++ [true])⟩ := by
  simpa [row] using run 2 3 7 0 1 4 [true] [false] [true] false

-- Mixed rows use the current column, and a zero auxiliary counter uses natural subtraction.
example : row 2 3 7 0 1 4 [false, true] [true] =
    (3, block 2 3 7 0 2 3 ++ [true]) := rfl

example : row 2 3 7 0 1 0 [true] [] = (0, block 2 3 7 0 1 0) := by
  simp [row]
