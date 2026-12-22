/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.CommonPalindrome.Recurrence
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.CommonPalindrome.Recurrence

/-! Selection compares lengths rather than lexicographic values or endpoint span. -/

namespace Cslib.Algorithms.Lean.CommonPalindrome.TestsRecurrence

private def check : IO Unit := do
  unless longest ([[9],[0,1],[]] : List (List ℕ)) == [0,1] &&
      (longest ([] : List (List ℕ))).isEmpty do throw (IO.userError "wrong alternative")
#eval check

end Cslib.Algorithms.Lean.CommonPalindrome.TestsRecurrence
