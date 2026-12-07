/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TreewidthPerfectEliminationBipartiteDefs

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthPerfectEliminationBipartite

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.Treewidth
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPerfectEliminationBipartite
  (IsPerfectEliminationBipartite IsPerfectEdgeEliminationOrdering IsBisimplicialIn endpoints)

/-- A single edge `{0, 1}` with the bound `K`. -/
private abbrev edge (K : ℕ) : TreewidthInstance := (2, [(0, 1)], K)

/-- The triangle on `0, 1, 2` with the bound `K`. -/
private abbrev triangle (K : ℕ) : TreewidthInstance := (3, [(0, 1), (1, 2), (0, 2)], K)

private theorem edge_graph (K : ℕ) : Graph (edge K) = ⊤ := by
  show Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)] = ⊤
  ext u v
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

private theorem triangle_graph (K : ℕ) : Graph (triangle K) = ⊤ := by
  show Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)] = ⊤
  ext u v
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- A complete graph on `n` vertices has treewidth at most `K` exactly when `n ≤ K + 1`. -/
private theorem top_feasible_iff {i : TreewidthInstance} (h : Graph i = ⊤) :
    TreewidthFeasible i ↔ i.1 ≤ i.2.2 + 1 := by
  rw [treewidthFeasible_iff, h, SimpleGraph.hasTreewidthAtMost_top_iff, Fintype.card_fin]

/-- The cycle `0 - 1 - 2 - 3 - 4 - 5 - 0` with the bound `K`. -/
private abbrev c6 (K : ℕ) : TreewidthInstance :=
  (6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5)], K)

/-- The single edge is perfect elimination bipartite: its edge is bisimplicial. -/
private theorem edge_peb : IsPerfectEliminationBipartite (Graph (edge 0)) := by
  refine ⟨(Graph (edge 0)).colorable_of_fintype, [(0, 1)], ?_, ?_⟩
  · intro i hi
    obtain rfl : i = 0 := by simpa using hi
    simp only [List.getElem_cons_zero, List.take_zero]
    refine ⟨by simp [endpoints], by simp [endpoints], by rw [edge_graph]; decide, ?_⟩
    intro x hx' y hy' hx hy
    clear hx' hy'
    rw [edge_graph] at hx hy ⊢
    revert x y
    decide
  · intro x y hx _
    exfalso
    fin_cases x <;> simp [endpoints] at hx

set_option synthInstance.maxSize 512 in
/-- No edge of the 6-cycle is bisimplicial, so the 6-cycle has no perfect edge elimination
ordering, although it is bipartite. -/
private theorem c6_not_peb : ¬ IsPerfectEliminationBipartite (Graph (c6 0)) := by
  rintro ⟨-, es, h1, h2⟩
  have hadj : ∀ u v : Fin 6, (Graph (c6 0)).Adj u v ↔ u ≠ v ∧
      (((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5)] ∨
        ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5)]) :=
    fun u v => SimpleGraph.fromRel_adj _ _ _
  cases es with
  | nil => exact h2 0 1 (by simp [endpoints]) (by simp [endpoints]) ((hadj 0 1).2 (by decide))
  | cons e es =>
    obtain ⟨-, -, he, hb⟩ := h1 0 (by simp)
    simp only [List.getElem_cons_zero, List.take_zero] at he hb
    have hb' : ∀ x y, (Graph (c6 0)).Adj e.1 x → (Graph (c6 0)).Adj e.2 y →
        (Graph (c6 0)).Adj x y := fun x y => hb x (by simp [endpoints]) y (by simp [endpoints])
    simp only [hadj] at he hb'
    revert he hb'
    generalize e.1 = u
    generalize e.2 = v
    revert u v
    change ∀ u v : Fin 6, _
    decide

/-- A single edge is perfect elimination bipartite and has treewidth `1`: accepted with the
bound `1`. -/
example : treewidthPerfectEliminationBipartiteDec (bitEncode (edge 1)) = true := by
  have hw : PerfectEliminationBipartiteWellFormed (edge 1) :=
    ⟨by unfold WellFormed; decide, edge_peb⟩
  have hf : TreewidthFeasible (edge 1) := (top_feasible_iff (edge_graph 1)).2 (by decide)
  simp [treewidthPerfectEliminationBipartiteDec, bitDecode_bitEncode, hw, hf]

/-- With the bound `0` the single edge is a well-formed no-instance. -/
example : treewidthPerfectEliminationBipartiteDec (bitEncode (edge 0)) = false := by
  have hf : ¬ TreewidthFeasible (edge 0) := by rw [top_feasible_iff (edge_graph 0)]; decide
  simp [treewidthPerfectEliminationBipartiteDec, bitDecode_bitEncode, hf]

/-- The 6-cycle is not perfect elimination bipartite. -/
example : ¬ PerfectEliminationBipartiteWellFormed (c6 2) := fun h => c6_not_peb h.2

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : treewidthPerfectEliminationBipartiteDec [true] = false := by
  have h : bitDecode (α := TreewidthInstance) [true] = none := rfl
  simp [treewidthPerfectEliminationBipartiteDec, h]

end MetaMathlibExt.Complexity.NPComplete.TreewidthPerfectEliminationBipartite
