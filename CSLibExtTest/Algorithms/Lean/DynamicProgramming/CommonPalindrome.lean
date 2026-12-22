/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.CommonPalindrome
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.CommonPalindrome

/-! An odd optimum with skips in the two original words has explicit original positions. -/

namespace Cslib.Algorithms.Lean.CommonPalindrome.TestsCommonPalindrome

private def check : IO Unit := do
  let x : List ℕ := [0,4,1,5,0]; let y : List ℕ := [6,0,1,0]
  let (w,c) := solve x y
  unless w == [0,1,0] && (c.map fun (i,j) => (i.val,j.val)) == [(0,1),(2,2),(4,3)] do
    throw (IO.userError "wrong embedded common palindrome")
  unless (solve [] y).1.isEmpty && (solve [8] y).1.isEmpty do throw (IO.userError "empty optimum")
#eval check

end Cslib.Algorithms.Lean.CommonPalindrome.TestsCommonPalindrome
