/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DegreeConstrainedSubgraphDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.DegreeConstrainedSubgraph

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : DegreeConstrainedSubgraphInstance) :
    degreeConstrainedSubgraphDec (bitEncode i) = true ↔
      WellFormed i ∧ DegreeConstrainedSubgraphFeasible i := by
  simp [degreeConstrainedSubgraphDec, bitDecode_bitEncode]

/-- The edge `0 — 1` with the allowed degree lists `D`. -/
private abbrev edge (D : List (List ℕ)) : DegreeConstrainedSubgraphInstance := (D, [(0, 1)])

/-- The graph of the edge is the complete graph on two vertices. -/
private theorem edge_graph (a b : List ℕ) : Graph (edge [a, b]) = ⊤ := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> simp

/-- In the complete graph on two vertices every vertex has degree `1`. -/
private theorem top_degree (v : Fin 2)
    (inst : Fintype ((⊤ : SimpleGraph (Fin 2)).neighborSet v)) :
    (⊤ : SimpleGraph (Fin 2)).degree v = 1 := by
  classical
  have h := (SimpleGraph.IsRegularOfDegree.top (V := Fin 2)) v
  rw [show (1 : ℕ) = Fintype.card (Fin 2) - 1 by simp]
  convert h

/-- Taking the edge gives each vertex degree `1`, which both lists allow. -/
private theorem one_one_feasible : DegreeConstrainedSubgraphFeasible (edge [[1], [1]]) := by
  refine ⟨⊤, (edge_graph _ _).ge, fun v => ?_⟩
  rw [top_degree v _]
  fin_cases v <;> simp

/-- The decision problem accepts degree `1` at both ends. -/
example : degreeConstrainedSubgraphDec (bitEncode (edge [[1], [1]])) = true := by
  have hw : WellFormed (edge [[1], [1]]) := by unfold WellFormed; decide
  simp [degreeConstrainedSubgraphDec, bitDecode_bitEncode, hw, one_one_feasible]

/-- Degree `1` at vertex `0` needs the edge, which gives vertex `1` degree `1` too, so the
list `[0]` there cannot be met. -/
private theorem one_zero_infeasible :
    ¬ DegreeConstrainedSubgraphFeasible (edge [[1], [0]]) := by
  classical
  rintro ⟨H, -, hdeg⟩
  have h0 := hdeg 0
  have h1 := hdeg 1
  change _ ∈ [1] at h0
  change _ ∈ [0] at h1
  rw [List.mem_singleton] at h0 h1
  have e0 : H.degree 0 = 1 := by convert h0
  have e1 : H.degree 1 = 0 := by convert h1
  obtain ⟨w, hw⟩ := (H.degree_pos_iff_exists_adj 0).mp (by omega)
  have hw1 : w = 1 := by
    have := H.ne_of_adj hw
    fin_cases w <;> simp_all
  subst hw1
  have := (H.degree_pos_iff_exists_adj 1).mpr ⟨0, hw.symm⟩
  omega

/-- It rejects the well-formed lists `[1]` and `[0]`. -/
example : WellFormed (edge [[1], [0]]) ∧
    degreeConstrainedSubgraphDec (bitEncode (edge [[1], [0]])) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [degreeConstrainedSubgraphDec, bitDecode_bitEncode, one_zero_infeasible]⟩

/-- Malformed but feasible: the list `[1, 1]` repeats a degree, which the edge still meets;
the decision problem rejects the instance only through `WellFormed`. -/
example : DegreeConstrainedSubgraphFeasible (edge [[1, 1], [1]]) ∧
    degreeConstrainedSubgraphDec (bitEncode (edge [[1, 1], [1]])) = false := by
  have hw : ¬ WellFormed (edge [[1, 1], [1]]) := by unfold WellFormed; decide
  refine ⟨⟨⊤, (edge_graph _ _).ge, fun v => ?_⟩,
    by simp [degreeConstrainedSubgraphDec, bitDecode_bitEncode, hw]⟩
  rw [top_degree v _]
  fin_cases v <;> simp

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : degreeConstrainedSubgraphDec [true] = false := by
  have h : bitDecode (α := DegreeConstrainedSubgraphInstance) [true] = none := rfl
  simp [degreeConstrainedSubgraphDec, h]

end MetaMathlibExt.Complexity.NPComplete.DegreeConstrainedSubgraph
