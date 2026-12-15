/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostCorrectness
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostEnumeration
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostNumberedGraph
import Mathlib.Data.Sigma.Basic

/-!
# Numbered graph data for the turning-cost reduction

Choose an explicit order of the endpoints of every constructed edge. Number its two vertices
using the vertex enumeration, retaining edge order separately. The resulting canonical
edge and cost rows preserve all costs and both directions of the graph correctness proof.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula

open SimpleGraph SimpleGraph.EdgeIndexedMultigraph MetaMathlibExt.BitstringEncoding

variable {n : ℕ} (φ : TriangleFormula n)

/-- An orientation used only to print the two endpoints of each undirected edge. -/
def orderedEnds : φ.ReductionEdge → φ.ReductionVertex × φ.ReductionVertex
  | .inl ⟨v, .inl (i, _)⟩ => (.inl ⟨v, .inl i⟩, .inl ⟨v, .inl (junctionRingNext i)⟩)
  | .inl ⟨v, .inr (i, b)⟩ => (.inl ⟨v, .inl i⟩, .inl ⟨v, .inr (i, b)⟩)
  | .inr (.inl q) => (.inl (φ.cornerPort q 1), .inl (φ.cornerPort (q.1, junctionRingNext q.2) 0))
  | .inr (.inr (.inl w)) => (.inr (φ.apexNetwork.inputEnd w), .inr (φ.apexNetwork.outputEnd w))
  | .inr (.inr (.inr (.inl i))) =>
    (.inl (φ.apexTerminal (φ.apexPorts.get i)), .inr (.inl i))
  | .inr (.inr (.inr (.inr i))) =>
    (.inr (.inr (.inr (φ.capFirst i))), .inr (.inr (.inr (φ.capSecond i))))

/-- Forgetting the print orientation gives the original endpoints of the edge. -/
theorem orderedEnds_eq (e : φ.ReductionEdge) :
    φ.reductionGraph.ends e = s((φ.orderedEnds e).1, (φ.orderedEnds e).2) := by
  rcases e with ⟨_, (⟨_, _⟩ | ⟨_, _⟩)⟩ | (_ | (_ | (_ | _))) <;> rfl

/-- The two printed endpoints are distinct since the reduction graph is loopless. -/
theorem orderedEnds_ne (e : φ.ReductionEdge) : (φ.orderedEnds e).1 ≠ (φ.orderedEnds e).2 := by
  intro h
  exact φ.reductionGraph.loopless e _ ((φ.orderedEnds_eq e).trans (by rw [h]))

/-- Every turn cost of the construction is zero or one. -/
theorem reductionCosts_zero_or_one (x : φ.ReductionVertex) (p : Sym2 φ.ReductionEdge) :
    φ.reductionCosts x p = 0 ∨ φ.reductionCosts x p = 1 := by
  rcases x with ⟨v, (i | t)⟩ | w
  · obtain ⟨⟨a, b⟩, hp⟩ := Sym2.mk_surjective p
    change s(a, b) = p at hp
    subst p
    simp only [reductionCosts, Sym2.lift_mk]
    let c := match φ.localVariableEdge v a, φ.localVariableEdge v b with
      | some a', some b' => junctionRingCosts (.inl i) s(a', b')
      | _, _ => 0
    change c = 0 ∨ c = 1
    dsimp only [c]
    cases φ.localVariableEdge v a <;> cases φ.localVariableEdge v b
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · simp only [junctionRingCosts, Sym2.lift_mk]
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- Compare numbered vertices without using classical choice. -/
instance reductionVertexDecidableEq : DecidableEq φ.ReductionVertex := by
  letI : DecidableEq φ.VariableVertex :=
    @Sigma.instDecidableEqSigma φ.UsedVariable _ inferInstance (fun v =>
      inferInstanceAs (DecidableEq (JunctionRingVertex (φ.ringSize v))))
  exact inferInstanceAs (DecidableEq (φ.VariableVertex ⊕ φ.apexNetwork.Vertex))

/-- Compare numbered edge identities, including the index within each parallel group. -/
instance reductionEdgeDecidableEq : DecidableEq φ.ReductionEdge := by
  letI : DecidableEq φ.VariableEdge :=
    @Sigma.instDecidableEqSigma φ.UsedVariable _ inferInstance (fun v =>
      inferInstanceAs (DecidableEq (JunctionRingEdge (φ.ringSize v))))
  exact inferInstanceAs (DecidableEq (φ.VariableEdge ⊕ (φ.Corner ⊕ (φ.apexNetwork.Edge ⊕
    (Fin φ.apexPorts.length ⊕ Fin (φ.apexPorts.length / 2))))))

/-- Construct the ordered numbered graph used by the bitstring encoder. -/
def numberedReduction :
    NumberedGraph φ.reductionVertices.entries.length φ.reductionEdges.entries.length where
  endpoint k :=
    let e := φ.reductionEdges.numbering.symm k
    (φ.reductionVertices.numbering (φ.orderedEnds e).1,
      φ.reductionVertices.numbering (φ.orderedEnds e).2)
  loopless k h := φ.orderedEnds_ne (φ.reductionEdges.numbering.symm k)
    (φ.reductionVertices.numbering.injective h)
  weight v p := φ.reductionCosts (φ.reductionVertices.numbering.symm v)
    (Sym2.map φ.reductionEdges.numbering.symm p)
  zero_one v p := φ.reductionCosts_zero_or_one (φ.reductionVertices.numbering.symm v)
    (Sym2.map φ.reductionEdges.numbering.symm p)

/-- The numbered graph is a relabeling of the original graph, with both edge and vertex
identities numbered by their enumerations. -/
def numberedReduction_relabeling : Relabeling φ.reductionGraph φ.numberedReduction.graph where
  vertex := φ.reductionVertices.numbering
  edge := φ.reductionEdges.numbering
  ends_eq e := by
    rw [φ.orderedEnds_eq, Sym2.map_mk]
    change s(φ.reductionVertices.numbering
        (φ.orderedEnds (φ.reductionEdges.numbering.symm (φ.reductionEdges.numbering e))).1,
      φ.reductionVertices.numbering
        (φ.orderedEnds (φ.reductionEdges.numbering.symm (φ.reductionEdges.numbering e))).2) = _
    rw [Equiv.symm_apply_apply]

/-- The relabeling preserves every turn cost. -/
theorem numberedReduction_relabeling_costs (v : φ.ReductionVertex) (p : Sym2 φ.ReductionEdge) :
    φ.numberedReduction.weight (φ.numberedReduction_relabeling.vertex v)
      (Sym2.map φ.numberedReduction_relabeling.edge p) = φ.reductionCosts v p := by
  obtain ⟨⟨a, b⟩, hp⟩ := Sym2.mk_surjective p
  change s(a, b) = p at hp
  subst p
  simp only [numberedReduction, numberedReduction_relabeling, Sym2.map_mk, Equiv.symm_apply_apply]

/-- The zero-budget turning-cost instance for a prepared triangle formula. -/
def reductionData : TurningCostInstance := φ.numberedReduction.instanceData

/-- On a nonempty prepared formula, the exact canonical target encoding accepts precisely if
that formula is satisfiable. -/
theorem reductionData_accepts_iff (hne : 0 < φ.length) :
    zeroOneEulerianTurningCostMaxDegreeEightDec (bitEncode φ.reductionData) = true ↔
      ∃ a : Fin n → Bool, ∀ t ∈ φ, t.Satisfies a := by
  have hd (v : Fin φ.reductionVertices.entries.length) :
      0 < φ.numberedReduction.graph.degree v ∧ Even (φ.numberedReduction.graph.degree v) ∧
        φ.numberedReduction.graph.degree v ≤ 8 := by
    obtain ⟨u, rfl⟩ := φ.numberedReduction_relabeling.vertex.surjective v
    rw [φ.numberedReduction_relabeling.degree_eq]
    exact φ.reductionGraph_degree_pos_even_le u
  exact (φ.numberedReduction.instanceData_accepts_iff hd).trans
    ((φ.numberedReduction_relabeling.exists_zeroCostCircuit_iff φ.reductionCosts
      φ.numberedReduction.weight φ.numberedReduction_relabeling_costs).symm.trans
      (φ.exists_zeroCostCircuit_iff_satisfiable hne))

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula
