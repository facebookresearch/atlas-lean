/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.TreeVertexIntegrity.Adjacency
meta import CSLibExt.Algorithms.Lean.Graph.TreeVertexIntegrity.Adjacency

/-! Use only adjacency and sparse original labels; no rooting witness is passed to the solver. -/

namespace Cslib.Algorithms.Lean.TreeVertexIntegrity.TestsAdjacency

private def G : SimpleGraph ℕ := SimpleGraph.fromRel (fun x y => x = 17 ∧ y ∈ [3,11,28,39])
private instance : DecidableRel G.Adj := fun x y => inferInstanceAs
  (Decidable ((SimpleGraph.fromRel (fun a b : ℕ => a = 17 ∧ b ∈ [3,11,28,39])).Adj x y))
private def check : IO Unit := do
  let some (k,z) := fromGraph G {3,11,17,28,39} | throw (IO.userError "tree rejected")
  unless k == 1 && z.cut == {17} && z.pack.length == 1 do throw (IO.userError "wrong star cut")
  let triangle := (⊤ : SimpleGraph (Fin 3))
  unless (decompose triangle Finset.univ).isNone do throw (IO.userError "cycle not rejected")
#eval check

end Cslib.Algorithms.Lean.TreeVertexIntegrity.TestsAdjacency
