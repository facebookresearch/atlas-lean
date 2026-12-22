/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.CommonPalindrome.Traceback
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.CommonPalindrome.Traceback

import Mathlib.Data.Finset.Card

/-! Three embeddings can spell one optimum; two different optimal words can also tie. -/

namespace Cslib.Algorithms.Lean.CommonPalindrome.TestsTraceback

private def check : IO Unit := do
  let x : List ℕ := [1,1,1]; let y : List ℕ := [1,1]
  unless (alignments x y).card == 3 && words x y == {[1,1]} do
    throw (IO.userError "merged distinct embeddings or duplicated spelling")
  let z : List ℕ := [0,1]
  unless words z z == {[0],[1]} && (alignments z z).card == 2 do throw (IO.userError "lost tie")
  unless words x [] == {[]} && (alignments x []).card == 1 do throw (IO.userError "empty witness")
#eval check

end Cslib.Algorithms.Lean.CommonPalindrome.TestsTraceback
