/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.InducedSubgraphWithPropertyPiDefs

namespace MetaMathlibExt.Complexity.NPComplete.InducedSubgraphWithPropertyPi

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Adjacency in an edge-list graph, as a decidable condition on the list. -/
private theorem adj_iff (n : ℕ) (es : List (ℕ × ℕ)) (a b : Fin n) :
    (Cslib.Complexity.Karp.edgeGraph n es).Adj a b ↔
      a ≠ b ∧ (((a : ℕ), (b : ℕ)) ∈ es ∨ ((b : ℕ), (a : ℕ)) ∈ es) := by
  simp [Cslib.Complexity.Karp.edgeGraph]

/-- The property of having no edges. -/
private def edgeless : GraphProperty := fun _ G => ∀ a b, ¬ G.Adj a b

/-- Having no edges is hereditary: an induced subgraph of an edgeless graph is edgeless. -/
example : IsHereditary edgeless := fun _ _ _ _ h a b hab => h _ _ (by simpa using hab)

/-- Having no edges is nontrivial: empty graphs have it, complete graphs on two or more vertices
do not. -/
example : IsNontrivial edgeless := by
  refine ⟨fun m => ⟨m, le_rfl, ⊥, fun _ _ h => h⟩, fun m => ⟨m + 2, by omega, ⊤, ?_⟩⟩
  intro h
  exact h 0 1 (by simp)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (Φ : GraphProperty) (i : InducedSubgraphWithPropertyPiInstance) :
    inducedSubgraphWithPropertyPiDec Φ (bitEncode i) = true ↔
      WellFormed i ∧ InducedSubgraphWithPropertyPiFeasible Φ i := by
  simp [inducedSubgraphWithPropertyPiDec, bitDecode_bitEncode]

/-- The property language accepts exactly the encodings of simple graphs with the property. -/
example (Φ : GraphProperty) (g : ℕ × List (ℕ × ℕ)) :
    propertyDec Φ (bitEncode g) = true ↔
      SimpleEdgeList g.1 g.2 ∧ Φ g.1 (Cslib.Complexity.Karp.edgeGraph g.1 g.2) := by
  simp [propertyDec, bitDecode_bitEncode]

/-- The edge on two vertices; it asks for an edgeless induced subgraph on one vertex. -/
private abbrev edgeOne : InducedSubgraphWithPropertyPiInstance := (2, [(0, 1)], 1)

/-- The edge on two vertices, asking for an edgeless induced subgraph on both vertices. -/
private abbrev edgeTwo : InducedSubgraphWithPropertyPiInstance := (2, [(0, 1)], 2)

/-- One vertex of the edge spans an edgeless induced subgraph. -/
private theorem edgeOne_feasible : InducedSubgraphWithPropertyPiFeasible edgeless edgeOne :=
  ⟨1, le_rfl, ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b⟩, fun a b h => by
    simp [Subsingleton.elim a b] at h⟩

/-- The decision problem accepts the one-vertex request on the edge. -/
example : inducedSubgraphWithPropertyPiDec edgeless (bitEncode edgeOne) = true := by
  have hw : WellFormed edgeOne := by unfold WellFormed SimpleEdgeList; decide
  simp [inducedSubgraphWithPropertyPiDec, bitDecode_bitEncode, hw, edgeOne_feasible]

/-- Both vertices of the edge induce the edge itself, so no edgeless subgraph has two vertices. -/
private theorem edgeTwo_infeasible : ¬ InducedSubgraphWithPropertyPiFeasible edgeless edgeTwo := by
  rintro ⟨m, hm, f, hΦ⟩
  have hle := Fintype.card_le_of_embedding f
  simp only [Fintype.card_fin] at hle
  obtain rfl : m = 2 := by simp at hm; omega
  have hne : f 0 ≠ f 1 := fun h => absurd (f.injective h) (by decide)
  have key : ∀ x y : Fin 2, x ≠ y → (Graph edgeTwo).Adj x y := by
    simp only [Graph, adj_iff]
    decide
  exact hΦ 0 1 (by simpa using key _ _ hne)

/-- The decision problem rejects the well-formed two-vertex request on the edge. -/
example : WellFormed edgeTwo ∧
    inducedSubgraphWithPropertyPiDec edgeless (bitEncode edgeTwo) = false := by
  refine ⟨by unfold WellFormed SimpleEdgeList; decide, ?_⟩
  simp [inducedSubgraphWithPropertyPiDec, bitDecode_bitEncode, edgeTwo_infeasible]

/-- With size bound `0` the empty subgraph satisfies feasibility on its own. -/
private theorem zero_feasible :
    InducedSubgraphWithPropertyPiFeasible edgeless ((2, [(0, 1)], 0) :
      InducedSubgraphWithPropertyPiInstance) :=
  ⟨0, le_rfl, ⟨Fin.elim0, fun a => a.elim0⟩, fun a => a.elim0⟩

/-- Well-formedness requires a positive size bound, so the decision problem rejects bound `0`. -/
example : ¬ WellFormed ((2, [(0, 1)], 0) : InducedSubgraphWithPropertyPiInstance) ∧
    inducedSubgraphWithPropertyPiDec edgeless
      (bitEncode ((2, [(0, 1)], 0) : InducedSubgraphWithPropertyPiInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1)], 0) : InducedSubgraphWithPropertyPiInstance) := by
    unfold WellFormed SimpleEdgeList; decide
  exact ⟨hw, by simp [inducedSubgraphWithPropertyPiDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a size bound above the vertex count. -/
example : ¬ WellFormed ((2, [(0, 1)], 3) : InducedSubgraphWithPropertyPiInstance) := by
  unfold WellFormed SimpleEdgeList; decide

/-- Malformed: an edge listed in both directions. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)], 1) : InducedSubgraphWithPropertyPiInstance) := by
  unfold WellFormed SimpleEdgeList; decide

/-- The property language accepts the edgeless graph on two vertices and rejects the edge. -/
example : propertyDec edgeless (bitEncode ((2, []) : ℕ × List (ℕ × ℕ))) = true ∧
    propertyDec edgeless (bitEncode ((2, [(0, 1)]) : ℕ × List (ℕ × ℕ))) = false := by
  have h1 : SimpleEdgeList 2 [] := by unfold SimpleEdgeList; decide
  have h2 : edgeless 2 (Cslib.Complexity.Karp.edgeGraph 2 []) := by
    intro a b h; simp [Cslib.Complexity.Karp.edgeGraph] at h
  have h3 : ¬ edgeless 2 (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]) := fun h =>
    h 0 1 (by simp [Cslib.Complexity.Karp.edgeGraph])
  constructor
  · simp [propertyDec, bitDecode_bitEncode, h1, h2]
  · simp [propertyDec, bitDecode_bitEncode, h3]

/-- A lone continuation bit is a truncated instance encoding. -/
example (Φ : GraphProperty) : inducedSubgraphWithPropertyPiDec Φ [true] = false := by
  have h : bitDecode (α := InducedSubgraphWithPropertyPiInstance) [true] = none := rfl
  simp [inducedSubgraphWithPropertyPiDec, h]

end MetaMathlibExt.Complexity.NPComplete.InducedSubgraphWithPropertyPi
