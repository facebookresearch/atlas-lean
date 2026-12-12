/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementWeightedTreesDefs
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementWeightedTrees

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MinimumCutLinearArrangementWeightedTreesInstance) :
    minimumCutLinearArrangementWeightedTreesDec (bitEncode i) = true ↔
      WellFormed i ∧ MinimumCutLinearArrangementWeightedTreesFeasible i := by
  simp [minimumCutLinearArrangementWeightedTreesDec, bitDecode_bitEncode]

/-- The edge list `[(0, 1)]` gives the path graph on two vertices. -/
private theorem edge_graph : Cslib.Complexity.Karp.edgeGraph 2 [(0,
    1)] = SimpleGraph.pathGraph 2 := by
  ext u v
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.pathGraph_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The edge list `[(0, 1), (1, 2)]` gives the path graph on three vertices. -/
private theorem p3_graph :
    Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2)] = SimpleGraph.pathGraph 3 := by
  ext u v
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.pathGraph_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The single edge of weight `w` with bound `K`. -/
private abbrev edge (w K : ℕ) : MinimumCutLinearArrangementWeightedTreesInstance :=
  (2, [((0, 1), w)], K)

/-- The single edge is a tree. -/
private theorem edge_isTree (w K : ℕ) : (Graph (edge w K)).IsTree := by
  show (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]).IsTree
  rw [edge_graph]
  exact SimpleGraph.isTree_pathGraph_add_one 1

/-- The numbering `0, 1` crosses the edge once, with its weight. -/
private theorem edge_feasible (w K : ℕ) (h : w ≤ K) :
    MinimumCutLinearArrangementWeightedTreesFeasible (edge w K) := by
  refine ⟨[0, 1], (show [0, 1].Perm (List.range 2) by decide), fun j hj => ?_⟩
  obtain rfl : j = 0 := by change j + 1 < 2 at hj; omega
  simpa using h

/-- The single edge of weight `1` is a weighted tree with cutwidth `1`: the decision problem
accepts the bound `1`. -/
example : minimumCutLinearArrangementWeightedTreesDec (bitEncode (edge 1 1)) = true := by
  have hw : WellFormed (edge 1 1) :=
    ⟨by decide, edge_isTree 1 1, by decide, by decide⟩
  simp [minimumCutLinearArrangementWeightedTreesDec, bitDecode_bitEncode, hw,
    edge_feasible 1 1 le_rfl]

/-- A numbering of `n > 0` vertices starts with one of them. -/
private theorem perm_cons {n : ℕ} (hn : 0 < n) (perm : List ℕ) (hp : perm.Perm (List.range n)) :
    ∃ a rest, perm = a :: rest ∧ a < n := by
  cases perm with
  | nil => exact absurd hp.length_eq (by simp; omega)
  | cons a rest => exact ⟨a, rest, rfl, List.mem_range.mp (hp.subset List.mem_cons_self)⟩

/-- Weights count: the only cut position is crossed by the edge of weight `2`, so the
well-formed bound `1` is rejected. -/
example : WellFormed (edge 2 1) ∧
    minimumCutLinearArrangementWeightedTreesDec (bitEncode (edge 2 1)) = false := by
  have h : ¬ MinimumCutLinearArrangementWeightedTreesFeasible (edge 2 1) := by
    rintro ⟨perm, hp, hcut⟩
    obtain ⟨a, rest, rfl, ha⟩ := perm_cons (by decide) perm hp
    have h0 := hcut 0 (by decide)
    change a < 2 at ha
    interval_cases a <;> simp at h0
  exact ⟨⟨by decide, edge_isTree 2 1, by decide, by decide⟩,
    by simp [minimumCutLinearArrangementWeightedTreesDec, bitDecode_bitEncode, h]⟩

/-- The path `0 - 1 - 2` with unit weights has cutwidth `1`: in the numbering `0, 1, 2` each cut
position is crossed by one edge. -/
example : WellFormed ((3, [((0, 1), 1), ((1, 2), 1)], 1) :
      MinimumCutLinearArrangementWeightedTreesInstance) ∧
    MinimumCutLinearArrangementWeightedTreesFeasible
      ((3, [((0, 1), 1), ((1, 2), 1)], 1) : MinimumCutLinearArrangementWeightedTreesInstance) := by
  refine ⟨⟨by decide, ?_, by decide, by decide⟩,
    ⟨[0, 1, 2], (show [0, 1, 2].Perm (List.range 3) by decide), fun j hj => ?_⟩⟩
  · show (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2)]).IsTree
    rw [p3_graph]
    exact SimpleGraph.isTree_pathGraph_add_one 2
  · have : j = 0 ∨ j = 1 := by change j + 1 < 3 at hj; omega
    rcases this with rfl | rfl <;> decide

/-- The triangle `0 - 1 - 2 - 0` with unit weights and bound `3`. -/
private abbrev tri : MinimumCutLinearArrangementWeightedTreesInstance :=
  (3, [((0, 1), 1), ((1, 2), 1), ((0, 2), 1)], 3)

/-- The triangle has three edges on three vertices, so it is not a tree, although every
numbering meets the bound `3`, the total weight: the decision problem rejects it. -/
example : MinimumCutLinearArrangementWeightedTreesFeasible tri ∧
    minimumCutLinearArrangementWeightedTreesDec (bitEncode tri) = false := by
  have htop : Graph tri = ⊤ := by
    ext u v
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
      SimpleGraph.top_adj]
    fin_cases u <;> fin_cases v <;> decide
  have h : ¬ WellFormed tri := by
    rintro ⟨-, hT, -, -⟩
    rw [htop] at hT
    classical
    have := hT.card_edgeFinset
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at this
    simp at this
  refine ⟨⟨List.range 3, List.Perm.refl _, fun j _ => ?_⟩,
    by simp [minimumCutLinearArrangementWeightedTreesDec, bitDecode_bitEncode, h]⟩
  refine le_trans ?_ (le_of_eq (rfl : ([((0, 1), 1), ((1, 2), 1), ((0, 2),
      1)].map Prod.snd).sum = 3))
  exact List.Sublist.sum_le_sum ((List.filter_sublist).map _) (fun _ _ => Nat.zero_le _)

/-- Weights must be positive: a weight-`0` edge is never a cost, but it is malformed. -/
example : MinimumCutLinearArrangementWeightedTreesFeasible (edge 0 1) ∧ ¬ WellFormed (edge 0 1) :=
  ⟨edge_feasible 0 1 (by decide), fun h => absurd (h.2.2.1 ((0, 1), 0) (by simp)) (by decide)⟩

/-- The bound must be positive. -/
example : ¬ WellFormed (edge 1 0) := fun h => absurd h.2.2.2 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : minimumCutLinearArrangementWeightedTreesDec [true] = false := by
  have h : bitDecode (α := MinimumCutLinearArrangementWeightedTreesInstance) [true] = none := rfl
  simp [minimumCutLinearArrangementWeightedTreesDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementWeightedTrees
