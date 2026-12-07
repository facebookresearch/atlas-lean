/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Algorithms.Lean.Graph.BottleneckSearch.Input

open Cslib.Algorithms.Lean.BottleneckSearch

/-! # Numbering the edges of a simple graph for bottleneck search -/

private def triangle : SimpleGraph (Fin 3) := ⊤

private def edges : List triangle.edgeSet :=
  [⟨s(1, 0), by rw [SimpleGraph.mem_edgeSet]; change (1 : Fin 3) ≠ 0; decide⟩,
   ⟨s(2, 1), by rw [SimpleGraph.mem_edgeSet]; change (2 : Fin 3) ≠ 1; decide⟩,
   ⟨s(2, 0), by rw [SimpleGraph.mem_edgeSet]; change (2 : Fin 3) ≠ 0; decide⟩]

private def keys (e : triangle.edgeSet) : Nat :=
  if e.val = s(2, 0) then 10 else e.val.inf.val + e.val.sup.val

private def encoded : SearchState Nat := edgeListInput keys edges 0 2

#guard encoded.edges.map (fun e ↦ (e.left, e.right, e.key)) == [(0, 1, 1), (1, 2, 3), (0, 2, 10)]
#guard (bottleneckPathLinear encoded).ret == some (((3 : Nat) : WithBot Nat), [0, 1, 2])
