/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Matching.EndpointDeletion

open SimpleGraph MathlibExt.Combinatorics.Matching

namespace EndpointDeletionTests

-- The empty matching on a nonempty edge is neither maximal nor a factor-two approximation.
example {V : Type*} [Finite V] {G : SimpleGraph V} {a b : V} (h : G.Adj a b) :
    ¬Maximal Subgraph.IsMatching (⊥ : G.Subgraph) ∧
      ¬matchingNum G ≤ 2 * (⊥ : G.Subgraph).edgeSet.ncard := by
  constructor
  · intro H
    have hle := H.2 (Subgraph.IsMatching.subgraphOfAdj h) bot_le
    exact Subgraph.not_bot_adj (hle.2 (G.subgraphOfAdj_adj_self h))
  · have := ncard_le_matchingNum (Subgraph.IsMatching.subgraphOfAdj h)
    simp [edgeSet_subgraphOfAdj] at this ⊢
    omega

-- The leaf lemma supplies a maximum containing the chosen edge, not just its cardinality.
example : ∃ M : (⊤ : SimpleGraph (Fin 2)).Subgraph,
    IsMaximumMatching ⊤ M ∧ M.Adj 0 1 := by
  apply exists_maximumMatching_with_leaf (by decide)
  decide

end EndpointDeletionTests
