/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Alignment.POASuffixDistances
meta import CSLibExt.Bioinformatics.Alignment.POASuffixDistances

/-! # Tests of POA suffix preprocessing and the linear-gap lookup -/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Alignment.POASuffixDistances.Test

open Cslib.Algorithms.Lean Cslib.Bioinformatics.Alignment.POAGapHeuristic
open Cslib.Bioinformatics.Alignment.POASuffixDistances

-- 0 reaches 5 directly or through 1 then 2. Its other branch, 3 → 4, cannot reach 5.
-- Vertex 6 is isolated. The second occurrence of 0 → 1 must be visited but not alter distances.
private def outgoing (v : Fin 7) : List (Fin 7) :=
  if v = 0 then [5, 1, 3, 1]
  else if v = 1 then [2]
  else if v = 2 then [5]
  else if v = 3 then [4]
  else []

private def adjacency : DirectedAdjacency (Fin 7) :=
  ⟨List.finRange 7, List.nodup_finRange 7, by simp, outgoing⟩

private def graph : POAGraph (Fin 7) Char where
  graph := adjacency.toDigraph
  acyclic := by
    apply Digraph.IsTopologicalOrder.isAcyclic (σ := finCongr (Fintype.card_fin 7).symm)
    change ∀ u v : Fin 7, v ∈ outgoing u → u < v
    decide +kernel
  start := 0
  sink := 5
  start_ne_sink := by decide
  start_no_in := by
    change ∀ v : Fin 7, (0 : Fin 7) ∉ outgoing v
    decide +kernel
  sink_no_out := by
    change ∀ v : Fin 7, v ∉ outgoing 5
    decide +kernel
  label := fun v => if v = 1 then 'A' else 'B'

-- A certified order not equal to the numeric ordering of the vertices.
private def input : Input graph where
  graph := adjacency
  edge_iff := fun _ _ => Iff.rfl
  order := [6, 0, 3, 1, 4, 2, 5]
  topological := by
    refine ⟨by decide, by decide, ?_⟩
    change ∀ u v : Fin 7, v ∈ outgoing u →
      ([6, 0, 3, 1, 4, 2, 5] : List (Fin 7)).idxOf u <
        ([6, 0, 3, 1, 4, 2, 5] : List (Fin 7)).idxOf v
    decide +kernel

private def costs : CostParams ℕ := ⟨3, 2, by decide, by decide⟩

#guard (preprocess input).ret.toArray.toList ==
  [some (1, 3), some (2, 2), some (1, 1), none, none, some (0, 0), none]

#guard (preprocess input).time == ⟨7, 7⟩

-- The starting vertex has 0 to 2 characters left, not 1 to 3. A query suffix of length 3
-- therefore forces one insertion; a 1-character reference suffix with no query forces a deletion.
#guard gapCostFromTable graph (preprocess input).ret 4 costs (0, 1) == some 2
#guard gapCostFromTable graph (preprocess input).ret 4 costs (1, 4) == some 2
#guard gapCostFromTable graph (preprocess input).ret 4 costs (0, 3) == some 0

#guard gapCostFromTable graph (preprocess input).ret 4 costs (5, 1) == some 6
#guard gapCostFromTable graph (preprocess input).ret 4 costs (5, 4) == some 0
#guard gapCostFromTable graph (preprocess input).ret 4 costs (3, 1) == none

end Cslib.Bioinformatics.Alignment.POASuffixDistances.Test
