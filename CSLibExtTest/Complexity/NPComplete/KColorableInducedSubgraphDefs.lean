/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.KColorableInducedSubgraphDefs

namespace MetaMathlibExt.Complexity.NPComplete.KColorableInducedSubgraph

open InducedSubgraphWithPropertyPi
  (InducedSubgraphWithPropertyPiInstance InducedSubgraphWithPropertyPiFeasible WellFormed
    SimpleEdgeList inducedSubgraphWithPropertyPiDec)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The edge on two vertices, asking for an induced subgraph on `m` vertices. -/
private abbrev edge (m : ℕ) : InducedSubgraphWithPropertyPiInstance := (2, [(0, 1)], m)

/-- The decision problem accepts exactly the encodings of well-formed instances with a
`k`-colourable induced subgraph of the requested size. -/
example (k : ℕ) (i : InducedSubgraphWithPropertyPiInstance) :
    kColorableInducedSubgraphDec k (bitEncode i) = true ↔
      WellFormed i ∧ InducedSubgraphWithPropertyPiFeasible (colorableProperty k) i := by
  simp [kColorableInducedSubgraphDec, inducedSubgraphWithPropertyPiDec, bitDecode_bitEncode]

/-- Every graph on two vertices is `2`-colourable, so the whole edge qualifies. -/
private theorem edge_two_colorable :
    InducedSubgraphWithPropertyPiFeasible (colorableProperty 2) (edge 2) :=
  ⟨2, le_rfl, Function.Embedding.refl _,
    by unfold colorableProperty; exact (SimpleGraph.colorable_of_fintype _).mono (by simp)⟩

/-- The decision problem with `k = 2` accepts the request for both vertices of the edge. -/
example : kColorableInducedSubgraphDec 2 (bitEncode (edge 2)) = true := by
  have hw : WellFormed (edge 2) := by unfold WellFormed SimpleEdgeList; decide
  simp [kColorableInducedSubgraphDec, inducedSubgraphWithPropertyPiDec, bitDecode_bitEncode, hw,
    edge_two_colorable]

/-- A single vertex is `1`-colourable, so one vertex of the edge qualifies. -/
private theorem edge_one_vertex :
    InducedSubgraphWithPropertyPiFeasible (colorableProperty 1) (edge 1) :=
  ⟨1, le_rfl, ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b⟩,
    by unfold colorableProperty; exact (SimpleGraph.colorable_of_fintype _).mono (by simp)⟩

/-- The decision problem with `k = 1` accepts the request for one vertex of the edge. -/
example : kColorableInducedSubgraphDec 1 (bitEncode (edge 1)) = true := by
  have hw : WellFormed (edge 1) := by unfold WellFormed SimpleEdgeList; decide
  simp [kColorableInducedSubgraphDec, inducedSubgraphWithPropertyPiDec, bitDecode_bitEncode, hw,
    edge_one_vertex]

/-- Both vertices induce the edge, which one colour cannot colour. -/
private theorem edge_one_colour_infeasible :
    ¬ InducedSubgraphWithPropertyPiFeasible (colorableProperty 1) (edge 2) := by
  rintro ⟨m, hm, f, ⟨C⟩⟩
  have hle := Fintype.card_le_of_embedding f
  simp only [Fintype.card_fin] at hle
  obtain rfl : m = 2 := by simp at hm; omega
  have hne : f 0 ≠ f 1 := fun h => absurd (f.injective h) (by decide)
  have key : ∀ x y : Fin 2, x ≠ y → (InducedSubgraphWithPropertyPi.Graph (edge 2)).Adj x y := by
    intro x y hxy
    simp only [InducedSubgraphWithPropertyPi.Graph, Cslib.Complexity.Karp.edgeGraph,
      SimpleGraph.fromRel_adj]
    revert x y
    decide
  exact C.valid (by simpa using key _ _ hne) (Subsingleton.elim _ _)

/-- The decision problem with `k = 1` rejects the well-formed request for both vertices. -/
example : WellFormed (edge 2) ∧ kColorableInducedSubgraphDec 1 (bitEncode (edge 2)) = false := by
  refine ⟨by unfold WellFormed SimpleEdgeList; decide, ?_⟩
  simp [kColorableInducedSubgraphDec, inducedSubgraphWithPropertyPiDec, bitDecode_bitEncode,
    edge_one_colour_infeasible]

/-- With size bound `0` the empty subgraph satisfies feasibility on its own. -/
private theorem edge_zero_feasible :
    InducedSubgraphWithPropertyPiFeasible (colorableProperty 1) (edge 0) :=
  ⟨0, le_rfl, ⟨Fin.elim0, fun a => a.elim0⟩,
    (SimpleGraph.colorable_of_fintype _).mono (by simp)⟩

/-- Well-formedness requires a positive size bound, so the decision problem rejects bound `0`. -/
example : ¬ WellFormed (edge 0) ∧ kColorableInducedSubgraphDec 1 (bitEncode (edge 0)) = false := by
  have hw : ¬ WellFormed (edge 0) := by unfold WellFormed SimpleEdgeList; decide
  exact ⟨hw, by simp [kColorableInducedSubgraphDec, inducedSubgraphWithPropertyPiDec,
    bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example (k : ℕ) : kColorableInducedSubgraphDec k [true] = false := by
  have h : bitDecode (α := InducedSubgraphWithPropertyPiInstance) [true] = none := rfl
  simp [kColorableInducedSubgraphDec, inducedSubgraphWithPropertyPiDec, h]

end MetaMathlibExt.Complexity.NPComplete.KColorableInducedSubgraph
