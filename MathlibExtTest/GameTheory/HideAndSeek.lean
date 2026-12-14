/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.HideAndSeek

open SimpleGraph Convexity MathlibExt.GameTheory.HideAndSeek

-- Against a pure hiding choice the mixed guarantee specializes to the fraction of the cover
-- incident to that particular edge; edges covered at both endpoints are counted twice.
example {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] (hb : G.IsBipartite)
    (C : Set V) (hc : G.IsVertexCover C) (hmin : ∀ D, G.IsVertexCover D → C.ncard ≤ D.ncard)
    (M : G.Subgraph) (hm : M.IsMatching) (hmax : ∀ N : G.Subgraph, N.IsMatching →
      N.edgeSet.ncard ≤ M.edgeSet.ncard) (e : G.edgeSet) :
    1 / (C.ncard : ℝ) ≤ {v ∈ C | v ∈ e.val}.ncard / (C.ncard : ℝ) := by
  classical
  have h := (uniform_optimal hb ⟨e.val, e.property⟩ C hc hmin M hm hmax).2.1
    (StdSimplex.single e)
  simpa [StdSimplex.weights_single, Finsupp.single_apply, ite_mul] using h
