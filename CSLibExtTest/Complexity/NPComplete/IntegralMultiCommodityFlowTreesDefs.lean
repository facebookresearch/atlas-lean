/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IntegralMultiCommodityFlowTreesDefs

namespace MetaMathlibExt.Complexity.NPComplete.IntegralMultiCommodityFlowTrees

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- One edge `0 - 1` of capacity `1`, one commodity from `0` to `1`, requirement `R`. -/
private abbrev edgeR (R : ℕ) : IntegralMultiCommodityFlowTreesInstance :=
  (2, [(0, 1, 1)], [(0, 1)], R)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : IntegralMultiCommodityFlowTreesInstance) :
    integralMultiCommodityFlowTreesDec (bitEncode i) = true ↔
      WellFormed i ∧ IntegralMultiCommodityFlowTreesFeasible i := by
  simp [integralMultiCommodityFlowTreesDec, bitDecode_bitEncode]

/-- Adjacency in an edge-list graph, as a decidable condition on the list. -/
private theorem adj_iff (n : ℕ) (es : List (ℕ × ℕ)) (a b : Fin n) :
    (Cslib.Complexity.Karp.edgeGraph n es).Adj a b ↔
      a ≠ b ∧ (((a : ℕ), (b : ℕ)) ∈ es ∨ ((b : ℕ), (a : ℕ)) ∈ es) := by
  simp [Cslib.Complexity.Karp.edgeGraph]

/-- A graph on two vertices has no cycle, since a cycle needs three distinct vertices. -/
private theorem acyclic_two (G : SimpleGraph (Fin 2)) : G.IsAcyclic := by
  intro v c hc
  have h3 := hc.isCircuit.three_le_length
  have h2 := hc.support_nodup.length_le_card
  simp [SimpleGraph.Walk.length_support] at h2
  omega

/-- The vertices `0` and `1` are adjacent in the one-edge tree. -/
private theorem edge_adj (R : ℕ) : (Graph (edgeR R)).Adj 0 1 := by
  simp [Graph, edges, adj_iff]

/-- The one-edge graph is a tree. -/
private theorem edge_isTree (R : ℕ) : (Graph (edgeR R)).IsTree := by
  refine ⟨⟨fun u v => ?_⟩, acyclic_two _⟩
  have r : (Graph (edgeR R)).Reachable 0 1 := (edge_adj R).reachable
  fin_cases u <;> fin_cases v
  · rfl
  · exact r
  · exact r.symm
  · rfl

/-- The commodity `0 → 1` routes over the edge `0 - 1`. -/
private theorem edge_onPath (R : ℕ) : OnPath (edgeR R) 0 1 0 1 :=
  ⟨0, 1, .cons (edge_adj R) .nil, rfl, rfl, by simp, by simp⟩

/-- One unit of the commodity meets the requirement `1`. -/
private theorem edge1_feasible : IntegralMultiCommodityFlowTreesFeasible (edgeR 1) := by
  refine ⟨fun _ => 1, ?_, by simp⟩
  intro e he
  simp only [List.mem_singleton] at he
  subst he
  simp [edge_onPath]

/-- The decision problem accepts the one-edge instance with requirement `1`. -/
example : integralMultiCommodityFlowTreesDec (bitEncode (edgeR 1)) = true := by
  have hw : WellFormed (edgeR 1) :=
    ⟨by unfold edges; decide, edge_isTree 1, by decide, by decide⟩
  simp [integralMultiCommodityFlowTreesDec, bitDecode_bitEncode, hw, edge1_feasible]

/-- The edge capacity `1` bounds the one commodity below the requirement `2`. -/
private theorem edge2_infeasible : ¬ IntegralMultiCommodityFlowTreesFeasible (edgeR 2) := by
  rintro ⟨f, hcap, hR⟩
  have h := hcap _ (List.mem_singleton_self _)
  simp [edge_onPath] at h hR
  omega

/-- The decision problem rejects the well-formed one-edge instance with requirement `2`. -/
example : WellFormed (edgeR 2) ∧
    integralMultiCommodityFlowTreesDec (bitEncode (edgeR 2)) = false := by
  refine ⟨⟨by unfold edges; decide, edge_isTree 2, by decide, by decide⟩, ?_⟩
  simp [integralMultiCommodityFlowTreesDec, bitDecode_bitEncode, edge2_infeasible]

/-- The edge `0 - 1` plus an isolated vertex `2`, with the same commodity and requirement `1`. -/
private abbrev forest : IntegralMultiCommodityFlowTreesInstance := (3, [(0, 1, 1)], [(0, 1)], 1)

/-- The isolated vertex is unreachable from `0`, so the graph is not a tree. -/
private theorem forest_not_tree : ¬ (Graph forest).IsTree := by
  intro h
  obtain ⟨p⟩ := h.connected.preconnected (0 : Fin 3) 2
  have nbr : ∀ u w : Fin 3, (Graph forest).Adj u w → u ≠ 2 → w ≠ 2 := by
    simp only [Graph, edges, adj_iff]
    decide
  have key : ∀ {u v : Fin 3} (q : (Graph forest).Walk u v), u ≠ 2 → v ≠ 2 := by
    intro u v q
    induction q with
    | nil => exact id
    | cons hadj _ ih => exact fun hu => ih (nbr _ _ hadj hu)
  exact key p (by decide) rfl

/-- The commodity still routes over the edge, so feasibility alone holds. -/
private theorem forest_feasible : IntegralMultiCommodityFlowTreesFeasible forest := by
  have hadj : (Graph forest).Adj 0 1 := by
    simp only [Graph, edges, adj_iff]
    decide
  refine ⟨fun _ => 1, ?_, by simp⟩
  intro e he
  simp only [List.mem_singleton] at he
  subst he
  have hon : OnPath forest 0 1 0 1 := ⟨0, 1, .cons hadj .nil, rfl, rfl, by simp, by simp⟩
  simp [hon]

/-- Well-formedness requires a tree, so the decision problem rejects the forest. -/
example : ¬ WellFormed forest ∧ integralMultiCommodityFlowTreesDec (bitEncode forest) = false := by
  have hw : ¬ WellFormed forest := fun h => forest_not_tree h.2.1
  exact ⟨hw, by simp [integralMultiCommodityFlowTreesDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the requirement `0`. -/
example : ¬ WellFormed (edgeR 0) := fun h => by simpa using h.2.2.2

/-- Malformed: a commodity whose source is its sink. -/
example : ¬ WellFormed ((2, [(0, 1, 1)], [(1, 1)], 1) : IntegralMultiCommodityFlowTreesInstance) :=
  fun h => by simpa using h.2.2.1 _ (List.mem_singleton_self _)

/-- Malformed: an edge listed in both directions. -/
example : ¬ WellFormed
    ((2, [(0, 1, 1), (1, 0, 1)], [(0, 1)], 1) : IntegralMultiCommodityFlowTreesInstance) :=
  fun h => absurd h.1 (by unfold edges; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : integralMultiCommodityFlowTreesDec [true] = false := by
  have h : bitDecode (α := IntegralMultiCommodityFlowTreesInstance) [true] = none := rfl
  simp [integralMultiCommodityFlowTreesDec, h]

end MetaMathlibExt.Complexity.NPComplete.IntegralMultiCommodityFlowTrees
