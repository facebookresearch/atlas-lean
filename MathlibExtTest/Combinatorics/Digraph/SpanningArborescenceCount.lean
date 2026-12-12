/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Digraph.SpanningArborescenceCount

-- The transitive triangle has two spanning arborescences at its first vertex.
private def triangle : Digraph (Fin 3) := Digraph.mk' fun i j => decide (i < j)

example : Nat.card {T : Digraph (Fin 3) // T ≤ triangle ∧ T.IsRootedTree 0} = 2 := by
  letI : DecidableRel triangle.Adj := inferInstanceAs (DecidableRel (Digraph.mk' _).Adj)
  rw [Digraph.card_spanning_rootedTrees]
  · decide
  · refine Digraph.isAcyclic_iff_wellFounded.mpr ?_
    exact Subrelation.wf (fun {a b} h => of_decide_eq_true h) (measure Fin.val).wf
