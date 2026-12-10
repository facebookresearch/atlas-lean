/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.DCJAdjacencyGraph

/-!
# Tests for the cycles and odd paths of the DCJ adjacency graph

With no genes there are no extremities, so the adjacency graph has no cycles and no odd paths.
A component that is a cycle is not an odd path.
-/

namespace DCJAdjacencyGraphTest

open WantedExt.Biology.ComputationalBiology.DCJDistanceWanted

/-- A cycle component is not an odd path. -/
example {N : ℕ} (A B : SimpleGraph (Fin (2 * N))) (K : (A ⊔ B).ConnectedComponent)
    (h : IsCycleComponent A B K) : ¬ IsOddPathComponent A B K :=
  fun hK => hK.1 h

/-- With no genes, the adjacency graph has no cycles. -/
example (A B : SimpleGraph (Fin (2 * 0))) : numCycles A B = 0 := by
  have : IsEmpty (A ⊔ B).ConnectedComponent :=
    ⟨fun K => K.ind fun v => Fin.elim0 (v.cast (by simp))⟩
  simp [numCycles]

end DCJAdjacencyGraphTest
