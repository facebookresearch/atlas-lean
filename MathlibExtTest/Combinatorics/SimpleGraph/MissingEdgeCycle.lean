/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.MissingEdgeCycle

open SimpleGraph

-- The two edges through vertex 1 close with 02, which was absent from the path.
example : ∃ p : (completeGraph (Fin 3)).Walk 0 0,
    p.IsCycle ∧ s(0, 2) ∈ p.edges ∧ ∀ e ∈ p.edges,
      e = s(0, 2) ∨ e ∈ ((completeGraph (Fin 3)).deleteEdges {s(0, 2)}).edgeSet := by
  apply exists_cycle_with_only_missingEdge (H := (completeGraph (Fin 3)).deleteEdges {s(0, 2)})
    (by exact deleteEdges_le _) (by decide)
  · simp
  · have a : ((completeGraph (Fin 3)).deleteEdges {s(0, 2)}).Adj 2 1 := by decide
    have b : ((completeGraph (Fin 3)).deleteEdges {s(0, 2)}).Adj 1 0 := by decide
    exact a.reachable.trans b.reachable
