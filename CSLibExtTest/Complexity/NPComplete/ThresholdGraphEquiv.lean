/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThresholdGraphEquiv
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.SimpleGraph.Star

namespace MetaMathlibExt.Complexity.NPComplete.ThresholdNumber

open Finset SimpleGraph

-- A single edge plus an isolated vertex. The edge has clique-weight sum exactly the bound,
-- whereas the other pairs exceed it. Negating both weights and bound without moving the
-- cutoff would lose this edge; the bridge yields a strict representation that retains it.
private def smallWeight (v : Fin 3) : ℕ := if v = 2 then 2 else 1

example : (edge (0 : Fin 3) 1).IsThresholdGraph := by
  apply (isThresholdGraph_iff _).mp
  refine ⟨fun v => (smallWeight v : ℝ), 2, fun S => ?_⟩
  have calcWeight : ∀ U : Finset (Fin 3),
      (edge (0 : Fin 3) 1).IsClique (U : Set (Fin 3)) ↔ ∑ v ∈ U, smallWeight v ≤ 2 := by
    simp only [isClique_iff, Set.Pairwise, Finset.mem_coe, edge_adj]
    decide +kernel
  rw [calcWeight]; change (∑ v ∈ S, smallWeight v) ≤ 2 ↔ (∑ v ∈ S, (smallWeight v : ℝ)) ≤ 2
  norm_cast

-- Conversely, obtain a bound that tests all cliques of a star, not just its two-vertex sets.
example {n : ℕ} (z : Fin n) : ThresholdNumber.IsThresholdGraph (starGraph z) := by
  apply (isThresholdGraph_iff _).mpr
  refine ⟨fun v => if v = z then 1 else 0, 0, fun u v huv => ?_⟩
  rw [starGraph_adj, and_iff_right huv]
  by_cases hu : u = z <;> by_cases hv : v = z <;> simp [hu, hv]

-- The obstruction now rules out a clique-weight representation in the complexity interface.
example : ¬ThresholdNumber.IsThresholdGraph (cycleGraph 4) := by
  rw [isThresholdGraph_iff, isThresholdGraph_iff_forbidden]
  exact fun h => h.2.1 ⟨Embedding.refl⟩

end MetaMathlibExt.Complexity.NPComplete.ThresholdNumber
