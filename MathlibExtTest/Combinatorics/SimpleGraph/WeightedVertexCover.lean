/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.WeightedVertexCover

/-! # Signed weights, ties and an empty vertex type -/

namespace MathlibExtTest.Combinatorics.SimpleGraph.WeightedVertexCover

private abbrev edge := SimpleGraph.completeGraph Bool

private def signedWeight (v : Bool) : ℤ := if v then 3 else -2

private theorem signed_optima :
    edge.maxIndepWeight signedWeight = 3 ∧ edge.minVertexCoverWeight signedWeight = -2 := by
  decide +kernel

-- With equal weights both singletons optimize; neither endpoint is privileged.
private theorem tied_optima (v : Bool) : edge.IsIndepSet (({v} : Finset Bool) : Set Bool) ∧
    ∑ _u ∈ ({v} : Finset Bool), (1 : ℤ) = edge.maxIndepWeight (fun _ => 1) := by
  apply (edge.maxWeightIndepSet_iff_compl_minWeightVertexCover (fun _ => (1 : ℤ)) {v}).2
  rw [← edge.mem_vertexCoverFinsets]
  cases v <;> decide +kernel

private theorem empty_graph_optima :
    (⊥ : SimpleGraph (Fin 0)).maxIndepWeight (fun _ => (1 : ℤ)) = 0 ∧
    (⊥ : SimpleGraph (Fin 0)).minVertexCoverWeight (fun _ => (1 : ℤ)) = 0 := by decide +kernel

end MathlibExtTest.Combinatorics.SimpleGraph.WeightedVertexCover
