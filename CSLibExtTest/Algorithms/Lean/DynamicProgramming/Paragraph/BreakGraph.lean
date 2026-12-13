/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.Paragraph.BreakGraph
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.Paragraph.BreakGraph

/-! A mandatory boundary prevents extension; a forbidden boundary is still traversable. -/

namespace Cslib.Algorithms.Lean.Paragraph.TestsBreakGraph

private def check : IO Unit := do
  let r : Style := ⟨10,fun _ => 0,fun _ => 3⟩
  let xs : List (Word ℕ) := [⟨7,2,1,.forbid,10⟩,⟨8,1,2,.force,-5⟩,⟨7,0,0,.forbid,50⟩]
  unless row r 0 0 xs == [(2,-5)] && row r 2 0 (xs.drop 2) == [(3,3)] do
    throw (IO.userError "incorrect width, mandatory endpoint, or last-line cost")
#eval check

end Cslib.Algorithms.Lean.Paragraph.TestsBreakGraph
