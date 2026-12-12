/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PairedMinCut.Walk

open MetaMathlibExt.TM2Program
open CSLibExt.Complexity.NPComplete.PairedMinCut
open Walk

-- Zero rows retain the earlier output and auxiliary index.
example : ∃ flag, RunLe prog 1 ⟨some .head, true, st 0 3 7 [] 0 0 0 0 4 [true]⟩
    ⟨some .done, flag, st 0 3 7 [] 0 0 0 0 4 [true]⟩ := by
  simpa [emitPrefix] using run 0 3 7 0 4 (by decide) [] [true] true (by decide)

-- A one-edge graph consumes its bit and emits all four frames in order.
example : ∃ flag, RunLe prog 281661 ⟨some .head, false, st 2 3 7 [true] 2 0 0 0 4 [true]⟩
    ⟨some .done, flag, st 2 3 7 [] 0 0 0 2 3 (Row.block 2 3 7 0 1 3 ++ [true])⟩ := by
  simpa [emitPrefix, Row.row] using run 2 3 7 2 4 (by decide) [true] [true] false (by decide)

-- A false adjacency bit leaves the auxiliary counter and output unchanged.
example : ∃ flag, RunLe prog 281661 ⟨some .head, false, st 2 3 7 [false] 2 0 0 0 4 [true]⟩
    ⟨some .done, flag, st 2 3 7 [] 0 0 0 2 4 [true]⟩ := by
  simpa [emitPrefix, Row.row] using run 2 3 7 2 4 (by decide) [false] [true] false (by decide)

-- Reverse input order assigns the largest auxiliary index first; prepending restores edge order.
example : emitPrefix 3 4 11 3 [true, false, true] 6 [true] =
    (4, Row.block 3 4 11 0 2 4 ++ (Row.block 3 4 11 1 2 5 ++ [true])) := by
  simp [emitPrefix, Row.row]

example : ∃ flag, RunLe prog 930721
    ⟨some .head, false, st 3 4 11 [true, false, true] 3 0 0 0 6 [true]⟩
    ⟨some .done, flag, st 3 4 11 [] 0 0 0 3 4
      (Row.block 3 4 11 0 2 4 ++ (Row.block 3 4 11 1 2 5 ++ [true]))⟩ := by
  simpa [emitPrefix, Row.row, List.append_assoc] using
    run 3 4 11 3 6 (by decide) [true, false, true] [true] false (by decide)
