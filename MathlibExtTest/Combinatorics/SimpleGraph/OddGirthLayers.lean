/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.OddGirthLayers

/-! Odd girth on a triangle and the absence of reachable candidates on a graph with no edges. -/

namespace SimpleGraph.OddGirthTests

example {V : Type*} : (⊥ : SimpleGraph V).oddCycleGirth = ⊤ := by
  rw [oddCycleGirth_eq_top_iff, ← oddLayerCandidates_eq_empty_iff]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨_,_,_,_,edge,_,_⟩; exact edge

private abbrev triangle : SimpleGraph (Fin 3) := ⊤

private theorem candidate : 3 ∈ triangle.oddLayerCandidates := by
  have a : triangle.Adj 0 1 := by decide
  have b : triangle.Adj 0 2 := by decide
  refine ⟨0,1,2,a.reachable, (by decide : triangle.Adj 1 2), ?_, ?_⟩ <;>
    simp [triangle.dist_eq_one_iff_adj.mpr a, triangle.dist_eq_one_iff_adj.mpr b]

example : IsLeast triangle.oddCycleLengths 3 := by
  apply isLeast_oddLayer_iff.mp
  refine ⟨candidate, ?_⟩
  intro n hn
  obtain ⟨_, ⟨⟨_, p, cycle, rfl⟩, _⟩, bound⟩ := exists_oddCycle_le_of_layer hn
  exact cycle.three_le_length.trans bound

end SimpleGraph.OddGirthTests
