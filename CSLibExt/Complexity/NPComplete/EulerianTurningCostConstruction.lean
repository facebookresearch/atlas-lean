/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostApexPorts
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostSwitchNetwork

/-!
# Assembling the bounded-degree turning-cost graph

Take the disjoint variable rings and the open apex switch network. Add one connector for each
clause edge and each apex input, and pair adjacent output endpoints of the apex network with
cap edges. A connector meets a degree-one terminal, changing its degree to two. Turns at these
terminal vertices and in the apex are free; only the variable junctions carry constraints.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula

open SimpleGraph SimpleGraph.EdgeIndexedMultigraph

variable {n : ℕ} (φ : TriangleFormula n)

/-- The apex network has one wire for every apex port of the variable rings. -/
def apexNetwork : SwitchNetwork φ.apexPorts.length := SwitchNetwork.universal _

/-- The vertices of the assembled graph, with the two kinds of component distinct. -/
abbrev ReductionVertex := φ.VariableVertex ⊕ φ.apexNetwork.Vertex

/-- The edge identities include the variable and apex components and each kind of connector. -/
abbrev ReductionEdge := φ.VariableEdge ⊕ (φ.Corner ⊕ (φ.apexNetwork.Edge ⊕
  (Fin φ.apexPorts.length ⊕ Fin (φ.apexPorts.length / 2))))

/-- The variable components inside the full vertex type. -/
def reductionVariableEmbedding : φ.VariableVertex ↪ φ.ReductionVertex :=
  ⟨Sum.inl, Sum.inl_injective⟩

/-- The apex component inside the full vertex type. -/
def reductionApexEmbedding : φ.apexNetwork.Vertex ↪ φ.ReductionVertex :=
  ⟨Sum.inr, Sum.inr_injective⟩

/-- A spoke connector joins a variable terminal to its indexed apex input. -/
def spokeConnections : EdgeIndexedMultigraph φ.ReductionVertex (Fin φ.apexPorts.length) where
  ends i := s(.inl (φ.apexTerminal (φ.apexPorts.get i)), .inr (.inl i))
  loopless i v h := by
    rcases Sym2.eq_iff.mp h with h | h <;> exact Sum.inl_ne_inr (h.1.trans h.2.symm)

/-- The first output index of an adjacent pair of apex wires. -/
def capFirst (i : Fin (φ.apexPorts.length / 2)) : Fin φ.apexPorts.length :=
  ⟨2 * i.val, by have := i.isLt; omega⟩

/-- The second output index of an adjacent pair of apex wires. -/
def capSecond (i : Fin (φ.apexPorts.length / 2)) : Fin φ.apexPorts.length :=
  ⟨2 * i.val + 1, by have := i.isLt; omega⟩

/-- A cap edge joins each adjacent pair of outputs in the apex network. -/
def capConnections : EdgeIndexedMultigraph φ.ReductionVertex
    (Fin (φ.apexPorts.length / 2)) where
  ends i := s(.inr (.inr (.inr (φ.capFirst i))), .inr (.inr (.inr (φ.capSecond i))))
  loopless i v h := by
    have hf : φ.capFirst i ≠ φ.capSecond i := by
      intro he
      have hx := congrArg Fin.val he
      change 2 * i.val = 2 * i.val + 1 at hx
      omega
    rcases Sym2.eq_iff.mp h with h | h <;>
      exact hf (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (h.1.trans h.2.symm))))

/-- The disjoint union of the components and the added connections. -/
def reductionGraph : EdgeIndexedMultigraph φ.ReductionVertex φ.ReductionEdge :=
  (φ.variableGraph.extendVertices φ.reductionVariableEmbedding).disjointSum
    ((φ.clauseConnections.extendVertices φ.reductionVariableEmbedding).disjointSum
      ((φ.apexNetwork.graph.extendVertices φ.reductionApexEmbedding).disjointSum
        (φ.spokeConnections.disjointSum φ.capConnections)))

/-- Travel from a global edge identity to its local variable-edge identity, when it is one of the
edges of the indicated variable ring. -/
def localVariableEdge (v : φ.UsedVariable) : φ.ReductionEdge →
    Option (JunctionRingEdge (φ.ringSize v))
  | .inl ⟨i, e⟩ => if h : i = v then some (h ▸ e) else none
  | .inr _ => none

/-- All costs away from a ring junction are zero. At a ring junction the costs are the costs of
its local port order. Nonincident pairs do not affect any circuit. -/
def reductionCosts : TurningCosts φ.ReductionVertex φ.ReductionEdge
  | .inl ⟨v, .inl i⟩ => Sym2.lift ⟨fun e f =>
      match φ.localVariableEdge v e, φ.localVariableEdge v f with
      | some a, some b => junctionRingCosts (.inl i) s(a, b)
      | _, _ => 0,
      by
        intro e f
        dsimp only
        cases φ.localVariableEdge v e <;> cases φ.localVariableEdge v f <;> simp [Sym2.eq_swap]⟩
  | _ => fun _ => 0

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation.TriangleFormula
