/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.Kemeny.Ties
meta import CSLibExt.Algorithms.Lean.DynamicProgramming.Kemeny.Ties

/-! Three cyclic ballots yield exactly three tied consensus rankings. -/

namespace Cslib.Algorithms.Lean.Kemeny.TestsTies

private def checkTies : IO Unit := do
  let v := [[0,1,2],[1,2,0],[2,0,1]]
  let some out := rankings 3 v | throw (IO.userError "valid ballots rejected")
  unless out.length==3 && v.all (fun q => out.contains q) && (solve 3 v).map Prod.fst==some 4 do
    throw (IO.userError "cyclic majority minima")
  unless (rankings 4 []).map List.length == some 24 do throw (IO.userError "voter-free ties")
  -- The depth and table supplied to the raw function matter even for one candidate.
  let U : Finset ℕ := {0}; let p (_ _ : ℕ) := 0
  unless traceback p (table p U 1) 0 U == [[]] && readRow (table p U 0) U == (0,[]) do
    throw (IO.userError "wrong-depth traceback or missing-layer fallback")
#eval checkTies

end Cslib.Algorithms.Lean.Kemeny.TestsTies
