/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostConnectorDegrees
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum

/-!
# Degree bounds of the assembled graph

The connectors change each open terminal's degree from one to two and do not change the
interior degrees. The only degrees in the assembled multigraph are two, four and eight.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula

open SimpleGraph SimpleGraph.EdgeIndexedMultigraph

variable {n : ℕ} (φ : TriangleFormula n)

/-- The degree at a variable vertex adds the ring, clause and spoke contributions. -/
theorem reductionGraph_degree_variable (v : φ.VariableVertex) :
    φ.reductionGraph.degree (.inl v) = φ.variableGraph.degree v +
      (φ.clauseConnections.degree v + φ.spokeConnections.degree (.inl v)) := by
  change φ.reductionGraph.degree (φ.reductionVariableEmbedding v) = _
  have hnot : φ.reductionVariableEmbedding v ∉ Set.range φ.reductionApexEmbedding := by
    rintro ⟨a, ha⟩
    exact Sum.inr_ne_inl ha
  have hcap : φ.capConnections.degree (φ.reductionVariableEmbedding v) = 0 :=
    φ.cap_degree_outside _ (fun _ => Sum.inl_ne_inr)
  simp only [reductionGraph, disjointSum_degree, extendVertices_degree_apply]
  rw [extendVertices_degree_outside _ _ hnot, hcap]
  simp only [zero_add, add_zero]
  rfl

/-- The degree at an apex vertex adds the switch network, spoke and cap contributions. -/
theorem reductionGraph_degree_apex (v : φ.apexNetwork.Vertex) :
    φ.reductionGraph.degree (.inr v) = φ.apexNetwork.graph.degree v +
      (φ.spokeConnections.degree (.inr v) + φ.capConnections.degree (.inr v)) := by
  change φ.reductionGraph.degree (φ.reductionApexEmbedding v) = _
  have hnot : φ.reductionApexEmbedding v ∉ Set.range φ.reductionVariableEmbedding := by
    rintro ⟨a, ha⟩
    exact Sum.inl_ne_inr ha
  simp only [reductionGraph, disjointSum_degree, extendVertices_degree_apply]
  rw [extendVertices_degree_outside _ _ hnot, extendVertices_degree_outside _ _ hnot]
  simp only [zero_add]
  rfl

/-- A completed variable junction still has degree eight. -/
theorem reductionGraph_degree_junction (v : φ.UsedVariable) (k : Fin (φ.ringSize v)) :
    φ.reductionGraph.degree (.inl ⟨v, .inl k⟩) = 8 := by
  rw [φ.reductionGraph_degree_variable, φ.clause_degree_junction, φ.spoke_degree_junction]
  simp only [variableGraph, sigmaUnion_degree_mk, junctionRing_degree_junction, add_zero]

/-- A variable terminal has one ring edge and exactly one added connector. -/
theorem reductionGraph_degree_variable_terminal (v : φ.UsedVariable)
    (t : Fin (φ.ringSize v) × Bool) :
    φ.reductionGraph.degree (.inl ⟨v, .inr t⟩) = 2 := by
  rw [φ.reductionGraph_degree_variable]
  have hd : φ.variableGraph.degree ⟨v, .inr t⟩ = 1 := by
    rcases t with ⟨i, b⟩
    simp only [variableGraph, sigmaUnion_degree_mk, junctionRing_degree_terminal]
  rw [hd]
  obtain ⟨p, hp⟩ := φ.exists_terminalSlot v t
  obtain ⟨q, s, h⟩ | ⟨a, h⟩ := φ.terminalVertex_clause_or_apex p
  · rw [← h.trans hp, φ.clause_degree_cornerPort, φ.spoke_degree_cornerPort]
  · rw [← h.trans hp, φ.clause_degree_apexTerminal, φ.spoke_degree_apexTerminal]

/-- An apex input has one switch-network edge and its unique spoke. -/
theorem reductionGraph_degree_input (w : Fin φ.apexPorts.length) :
    φ.reductionGraph.degree (.inr (.inl w)) = 2 := by
  rw [φ.reductionGraph_degree_apex, SwitchNetwork.graph_degree_input, φ.spoke_degree_input]
  rw [φ.cap_degree_outside _ (fun _ h => Sum.inl_ne_inr (Sum.inr.inj h))]

/-- An apex output has one switch-network edge and its unique cap. -/
theorem reductionGraph_degree_output (w : Fin φ.apexPorts.length) :
    φ.reductionGraph.degree (.inr (.inr (.inr w))) = 2 := by
  rw [φ.reductionGraph_degree_apex, SwitchNetwork.graph_degree_output, φ.cap_degree_output]
  rw [φ.spoke_degree_outside _ (fun _ => Sum.inr_ne_inl)
    (fun _ h => Sum.inr_ne_inl (Sum.inr.inj h))]

/-- An internal layer vertex of the apex receives no added connectors. -/
theorem reductionGraph_degree_layer (k : φ.apexNetwork.LayerVertex) :
    φ.reductionGraph.degree (.inr (.inr (.inl k))) =
      φ.apexNetwork.graph.degree (.inr (.inl k)) := by
  rw [φ.reductionGraph_degree_apex]
  rw [φ.spoke_degree_outside _ (fun _ => Sum.inr_ne_inl)
    (fun _ h => Sum.inr_ne_inl (Sum.inr.inj h))]
  rw [φ.cap_degree_outside _ (fun _ h => Sum.inl_ne_inr (Sum.inr.inj (Sum.inr.inj h)))]
  rfl

/-- Every vertex of the assembled graph has degree two, four or eight. -/
theorem reductionGraph_degree_cases (v : φ.ReductionVertex) :
    φ.reductionGraph.degree v = 2 ∨ φ.reductionGraph.degree v = 4 ∨
      φ.reductionGraph.degree v = 8 := by
  rcases v with ⟨v, k | t⟩ | (w | (l | w))
  · exact Or.inr (Or.inr (φ.reductionGraph_degree_junction v k))
  · exact Or.inl (φ.reductionGraph_degree_variable_terminal v t)
  · exact Or.inl (φ.reductionGraph_degree_input w)
  · rcases l with ⟨⟨k, w⟩, h⟩
    rw [φ.reductionGraph_degree_layer]
    have hp : φ.apexNetwork.representative k w = w := ite_eq_right h
    have he : φ.apexNetwork.layer k w = .inr (.inl ⟨(k, w), h⟩) := by
      apply congrArg (fun x : φ.apexNetwork.LayerVertex => (Sum.inr (Sum.inl x) :
        φ.apexNetwork.Vertex))
      exact Subtype.ext (Prod.ext rfl hp)
    rw [← he, SwitchNetwork.graph_degree_layer]
    split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  · exact Or.inl (φ.reductionGraph_degree_output w)

/-- The assembled multigraph has no isolated vertices and every degree is even and at most eight. -/
theorem reductionGraph_degree_pos_even_le (v : φ.ReductionVertex) :
    0 < φ.reductionGraph.degree v ∧ Even (φ.reductionGraph.degree v) ∧
      φ.reductionGraph.degree v ≤ 8 := by
  rcases φ.reductionGraph_degree_cases v with h | h | h
  · rw [h]; exact ⟨by decide, ⟨1, rfl⟩, by decide⟩
  · rw [h]; exact ⟨by decide, ⟨2, rfl⟩, by decide⟩
  · rw [h]; exact ⟨by decide, ⟨4, rfl⟩, by decide⟩

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula
