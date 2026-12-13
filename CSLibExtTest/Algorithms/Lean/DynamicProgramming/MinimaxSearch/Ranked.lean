/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.MinimaxSearch.Ranked
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.MinimaxSearch.Ranked
import CSLibExt.Algorithms.Lean.DynamicProgramming.OptimalBST.Basic
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.OptimalBST.Basic

/-! The same three numbers used as probe tolls and as query frequencies prefer different roots. -/

namespace Cslib.Algorithms.Lean.MinimaxSearch.TestsRanked

open Cslib.Algorithms.Lean.OptimalBST
private def p : Vector ℕ 3 := #v[10,1,10]
private def check : IO Unit := do
  let (k,T) := ranked p
  let .node i _ _ := T | throw (IO.userError "empty ranked tree")
  let expected := optimalBST p (Vector.replicate 4 0)
  unless i.val == 1 && k == 11 do throw (IO.userError "minimax tolls")
  unless expected.ret.1[0][3] == 33 && expected.ret.2[0][2] != some i do
    throw (IO.userError "frequency objective was confused with the probe-toll objective")
#eval check

end Cslib.Algorithms.Lean.MinimaxSearch.TestsRanked
