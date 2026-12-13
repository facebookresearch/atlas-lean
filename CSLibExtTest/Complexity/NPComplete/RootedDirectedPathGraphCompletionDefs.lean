/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RootedDirectedPathGraphCompletionDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.RootedDirectedPathGraphCompletion

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : RootedDirectedPathGraphCompletionInstance) :
    rootedDirectedPathGraphCompletionDec (bitEncode i) = true ↔ WellFormed i ∧
        RootedDirectedPathGraphCompletionFeasible i := by
  simp [rootedDirectedPathGraphCompletionDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : RootedDirectedPathGraphCompletionInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

/-- A graph whose distinct vertices are all adjacent is a rooted directed path graph: every vertex
gets the one-vertex path at the root of the one-vertex tree. -/
private theorem isRootedDirectedPathGraph_of_complete {n : ℕ} (H : SimpleGraph (Fin n))
    (hH : ∀ u v, u ≠ v → H.Adj u v) :
    IsRootedDirectedPathGraph H := by
  refine ⟨1, ⊥, 0, SimpleGraph.IsTree.of_subsingleton, fun _ => {0}, fun _ =>
    ⟨0, 0, .nil, SimpleGraph.Walk.IsPath.nil, by simp, by simp⟩, fun u v huv => ?_⟩
  simp [hH u v huv]

/-- The triangle with bound `0`: it is already a rooted directed path graph, so no edge is added
and the decision problem accepts. -/
example : rootedDirectedPathGraphCompletionDec (bitEncode ((3, [(0, 1), (1, 2), (0, 2)],
    0) : RootedDirectedPathGraphCompletionInstance)) = true := by
  have hw : WellFormed ((3, [(0, 1), (1, 2), (0, 2)],
      0) : RootedDirectedPathGraphCompletionInstance) := by unfold WellFormed; decide
  have hf : RootedDirectedPathGraphCompletionFeasible ((3, [(0, 1), (1, 2), (0, 2)],
      0) : RootedDirectedPathGraphCompletionInstance) :=
    ⟨_, le_rfl, by simp, isRootedDirectedPathGraph_of_complete _ fun u v huv => by
      rw [graph_adj]
      fin_cases u <;> fin_cases v <;> simp_all⟩
  simp [rootedDirectedPathGraphCompletionDec, bitDecode_bitEncode, hw, hf]

/-- The completion must contain the graph: the complete graph on two vertices is not contained in
the empty one. -/
example : ¬ ((⊤ : SimpleGraph (Fin 2)) ≤ ⊥) :=
    fun h => (h ((SimpleGraph.top_adj 0 1).2 (by decide)))

/-- The bound needs no condition: any `K` is well formed. -/
example : WellFormed ((3, [(0, 1), (1, 2), (0, 2)],
    7) : RootedDirectedPathGraphCompletionInstance) := by unfold WellFormed; decide

/-- A repeated edge is malformed, though the graph is still the triangle: the decision problem
rejects it. -/
example : rootedDirectedPathGraphCompletionDec (bitEncode ((3, [(0, 1), (1, 2), (0, 2), (0, 1)],
    0) : RootedDirectedPathGraphCompletionInstance)) = false := by
  have hw : ¬ WellFormed ((3, [(0, 1), (1, 2), (0, 2), (0, 1)],
      0) : RootedDirectedPathGraphCompletionInstance) := by
    unfold WellFormed; decide
  simp [rootedDirectedPathGraphCompletionDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : rootedDirectedPathGraphCompletionDec [true] = false := by
  have h : bitDecode (α := RootedDirectedPathGraphCompletionInstance) [true] = none := rfl
  simp [rootedDirectedPathGraphCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.RootedDirectedPathGraphCompletion
