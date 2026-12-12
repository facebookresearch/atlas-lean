/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PairedMinCut.Params

open MetaMathlibExt.TM2Program
open CSLibExt.Complexity.NPComplete.PairedMinCut.Params

example : ∃ flag, RunLe prog 20 ⟨some .cpM, false, st 0 0 0 0 0 0 0 0⟩
    ⟨some .done, flag, st 0 0 0 1 0 1 1 0⟩ := by
  simpa using run 0 0 0 false

-- The mixed three-vertex graph has two true edges, hence bound10 and paircount6.
example : ∃ flag, RunLe prog 980 ⟨some .cpM, true, st 3 1 2 0 0 0 0 0⟩
    ⟨some .done, flag, st 3 1 2 4 10 11 6 0⟩ := by
  simpa using run 3 1 2 true

-- The arithmetic primitive truncates subtraction; the top-level validity check is separate.
example : ∃ flag, RunLe prog 1620 ⟨some .cpM, false, st 2 5 1 0 0 0 0 0⟩
    ⟨some .done, flag, st 2 5 1 3 3 4 4 0⟩ := by
  simpa using run 2 5 1 false
