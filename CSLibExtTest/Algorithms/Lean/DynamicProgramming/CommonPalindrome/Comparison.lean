/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.CommonPalindrome.Comparison
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.CommonPalindrome.Comparison

/-! An ordinary LCS can be strictly longer than every palindromic common subsequence. -/

namespace Cslib.Algorithms.Lean.CommonPalindrome.TestsComparison

private def check : IO Unit := do
  let x : List ℕ := [0,1]
  let ordinary := (Cslib.Algorithms.Lean.longestCommonSubsequence x x).ret.1
  unless (solve x x).1.length == 1 && ordinary == 2 do
    throw (IO.userError "ordinary LCS is not the constrained optimum")
#eval check

end Cslib.Algorithms.Lean.CommonPalindrome.TestsComparison
