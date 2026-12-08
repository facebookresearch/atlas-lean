/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TreewidthDefs
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.Treewidth

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The path `0 - 1 - 2` with the bound `K`. -/
private abbrev path (K : ℕ) : TreewidthInstance := (3, [(0, 1), (1, 2)], K)

/-- The triangle on `0, 1, 2` with the bound `K`. -/
private abbrev triangle (K : ℕ) : TreewidthInstance := (3, [(0, 1), (1, 2), (0, 2)], K)

private theorem path_adj (K : ℕ) (u v : Fin 3) :
    (Graph (path K)).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2)] ∨ ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (1, 2)]) :=
  SimpleGraph.fromRel_adj _ _ _

private theorem triangle_graph (K : ℕ) : Graph (triangle K) = ⊤ := by
  show Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)] = ⊤
  ext u v
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- On two nodes, the complete graph is a tree. -/
private theorem top_two_isTree : (⊤ : SimpleGraph (Fin 2)).IsTree :=
  ⟨SimpleGraph.connected_top, SimpleGraph.IsAcyclic.of_card_le_two (by simp)⟩

/-- Every nonempty set of nodes of the two-node tree induces a connected graph. -/
private theorem top_two_induce_connected (s : Set (Fin 2)) (h : s.Nonempty) :
    ((⊤ : SimpleGraph (Fin 2)).induce s).Connected := by
  have := h.to_subtype
  convert SimpleGraph.connected_top (V := s)
  ext ⟨a, _⟩ ⟨b, _⟩
  simp [Subtype.ext_iff]

/-- The path has a decomposition of width `1`: the two bags `{0, 1}` and `{1, 2}` on the
two-node tree. -/
private theorem path_decomposition :
    IsTreeDecomposition (Graph (path 1)) (⊤ : SimpleGraph (Fin 2)) ![{0, 1}, {1, 2}] := by
  refine ⟨top_two_isTree, by decide, ?_, fun v => top_two_induce_connected _ ?_⟩
  · intro u v h
    rw [path_adj] at h
    revert u v
    decide
  · fin_cases v
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩

/-- The decision problem accepts the path with the bound `1`. -/
example : treewidthDec (bitEncode (path 1)) = true := by
  have hw : WellFormed (path 1) := by unfold WellFormed; decide
  have hf : TreewidthFeasible (path 1) :=
    ⟨2, ⊤, ![{0, 1}, {1, 2}], path_decomposition, by decide⟩
  simp [treewidthDec, bitDecode_bitEncode, hw, hf]

/-- A tree decomposition of a graph with an edge needs a bag containing both endpoints: the
single bag `{0, 1}` contains both endpoints of the edge `{0, 1}` but not of the edge `{1, 2}`. -/
example : ¬ IsTreeDecomposition (Graph (path 1)) (⊥ : SimpleGraph (Fin 1)) ![{0, 1}] := by
  rintro ⟨-, -, h, -⟩
  obtain ⟨x, -, hx⟩ := h 1 2 ((path_adj 1 1 2).2 (by decide))
  fin_cases x
  exact absurd hx (by decide)

/-- With the bound `0` the path is rejected: a graph with an edge has treewidth at least `1`. -/
example : WellFormed (path 0) ∧ treewidthDec (bitEncode (path 0)) = false := by
  have hw : WellFormed (path 0) := by unfold WellFormed; decide
  have hf : ¬ TreewidthFeasible (path 0) := by
    rw [treewidthFeasible_iff]
    exact SimpleGraph.not_hasTreewidthAtMost_zero_of_adj ((path_adj 0 0 1).2 (by decide))
  exact ⟨hw, by simp [treewidthDec, bitDecode_bitEncode, hf]⟩

/-- The triangle has treewidth `2`: it is rejected with the bound `1`. -/
example : treewidthDec (bitEncode (triangle 1)) = false := by
  have hf : ¬ TreewidthFeasible (triangle 1) := by
    rw [treewidthFeasible_iff, triangle_graph, SimpleGraph.hasTreewidthAtMost_top_iff]
    simp
  simp [treewidthDec, bitDecode_bitEncode, hf]

/-- The triangle is accepted with the bound `2`. -/
example : treewidthDec (bitEncode (triangle 2)) = true := by
  have hw : WellFormed (triangle 2) := by unfold WellFormed; decide
  have hf : TreewidthFeasible (triangle 2) := by
    rw [treewidthFeasible_iff, triangle_graph, SimpleGraph.hasTreewidthAtMost_top_iff]
    simp
  simp [treewidthDec, bitDecode_bitEncode, hw, hf]

/-- An edge listed in both directions is malformed. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)], 1) : TreewidthInstance) := by
  unfold WellFormed; decide

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : TreewidthInstance) :
    treewidthDec (bitEncode i) = true ↔ WellFormed i ∧ TreewidthFeasible i := by
  simp [treewidthDec, bitDecode_bitEncode]

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : treewidthDec [true] = false := by
  have h : bitDecode (α := TreewidthInstance) [true] = none := rfl
  simp [treewidthDec, h]

end MetaMathlibExt.Complexity.NPComplete.Treewidth
