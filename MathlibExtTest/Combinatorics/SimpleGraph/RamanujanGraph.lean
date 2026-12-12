/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.RamanujanGraph

/-! Tests for the definitions of Ramanujan and bipartite Ramanujan graphs. -/

namespace MathlibExtTest.Combinatorics.RamanujanGraph

open MathlibExt.Combinatorics.RamanujanGraph

/-- The graph with one vertex and no edges is Ramanujan of degree `0`: its only eigenvalue is
`0 = d`, which is exempt. -/
example : IsRamanujan (⊥ : SimpleGraph Unit) 0 := by
  refine ⟨SimpleGraph.connected_bot_iff.mpr ⟨inferInstance, inferInstance⟩,
    SimpleGraph.IsRegularOfDegree.bot, fun v hv _ => ?_⟩
  have h0 : ((⊥ : SimpleGraph Unit).isHermitian_adjMatrix ℝ).eigenvalues = 0 :=
    (Matrix.IsHermitian.eigenvalues_eq_zero_iff _).mpr (SimpleGraph.adjMatrix_bot)
  refine absurd ?_ hv
  have h := congrFun h0 v
  rw [Pi.zero_apply] at h
  rw [Nat.cast_zero]
  convert h

/-- A Ramanujan graph is connected, so the graph with two vertices and no edges is not one. -/
example (d : ℕ) : ¬ IsRamanujan (⊥ : SimpleGraph (Fin 2)) d := fun h =>
  SimpleGraph.not_connected_bot h.1

/-- On two vertices only the largest and the smallest eigenvalue exist, so every `d`-regular
bipartite graph there is bipartite Ramanujan; here the graph with no edges and `d = 0`. -/
example : IsBipartiteRamanujan (⊥ : SimpleGraph (Fin 2)) 0 := by
  refine ⟨SimpleGraph.IsRegularOfDegree.bot, ?_, fun i h0 hlast => ?_⟩
  · simpa using (⊥ : SimpleGraph (Fin 2)).colorable_of_fintype
  · have := i.isLt
    simp only [Fintype.card_fin] at this hlast
    omega

/-- A bipartite Ramanujan graph is `d`-regular. -/
example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (h : IsBipartiteRamanujan G d) : G.IsRegularOfDegree d :=
  h.1

end MathlibExtTest.Combinatorics.RamanujanGraph
