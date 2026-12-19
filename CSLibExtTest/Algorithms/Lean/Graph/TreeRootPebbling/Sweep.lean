/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.TreeRootPebbling.Sweep
meta import CSLibExt.Algorithms.Lean.Graph.TreeRootPebbling.Sweep

/-! Contributions from two children can form a pair at the parent. -/

namespace Cslib.Algorithms.Lean.TreeRootPebbling.SweepTests

private def es : List (Fin 4 × Fin 4) := [(2,1),(3,1),(1,0)]
private def c : Fin 4 → ℕ := ![0,0,2,3]
private def G := SimpleGraph.fromRel fun a b : Fin 4 => (a,b) ∈ es
private instance : DecidableRel G.Adj := inferInstanceAs
  (DecidableRel (SimpleGraph.fromRel fun a b : Fin 4 => (a,b) ∈ es).Adj)

example : Ordered 0 es := by simp [es,Ordered,verts]

private def check : IO Unit := do
  let (ms,d) := sweep es c
  unless ms == [(2,1),(3,1),(1,0)] && (List.finRange 4).map d == [1,0,0,1] do
    throw (IO.userError "the two child contributions must be pooled before the final move")
  unless (replay G c ms).map (fun z => (List.finRange 4).map z) == some [1,0,0,1] do
    throw (IO.userError "script does not replay to the claimed piles")
  unless (replay G c [(2,0)]).isNone && (replay G c [(1,0)]).isNone do
    throw (IO.userError "nonedges and insufficient piles must be rejected")

#eval check

end Cslib.Algorithms.Lean.TreeRootPebbling.SweepTests
