/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.InducedSubgraphIsomorphismDefs

namespace MetaMathlibExt.Complexity.NPComplete.InducedSubgraphIsomorphism

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Adjacency in an edge-list graph, as a decidable condition on the list. -/
private theorem adj_iff (n : ℕ) (es : List (ℕ × ℕ)) (a b : Fin n) :
    (Cslib.Complexity.Karp.edgeGraph n es).Adj a b ↔
      a ≠ b ∧ (((a : ℕ), (b : ℕ)) ∈ es ∨ ((b : ℕ), (a : ℕ)) ∈ es) := by
  simp [Cslib.Complexity.Karp.edgeGraph]

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : InducedSubgraphIsomorphismInstance) :
    inducedSubgraphIsomorphismDec (bitEncode i) = true ↔
      WellFormed i ∧ InducedSubgraphIsomorphismFeasible i := by
  simp [inducedSubgraphIsomorphismDec, bitDecode_bitEncode]

/-- An edge pattern embeds in an edge host by the identity. -/
private theorem edge_feasible :
    InducedSubgraphIsomorphismFeasible (2, [(0, 1)], 2, [(0, 1)]) :=
  ⟨id, Function.injective_id, fun _ _ => Iff.rfl⟩

/-- The decision problem accepts the edge pattern in the edge host. -/
example : inducedSubgraphIsomorphismDec (bitEncode (2, [(0, 1)], 2, [(0, 1)])) = true := by
  have hw : WellFormed (2, [(0, 1)], 2, [(0, 1)]) := by unfold WellFormed; decide
  simp [inducedSubgraphIsomorphismDec, bitDecode_bitEncode, hw, edge_feasible]

/-- A pattern with more vertices than the host has no injective placement. -/
private theorem too_large_infeasible :
    ¬ InducedSubgraphIsomorphismFeasible (1, [], 2, []) := by
  rintro ⟨f, hf, -⟩
  have := Fintype.card_le_of_injective f hf
  simp at this

/-- The decision problem rejects the well-formed two-vertex pattern in a one-vertex host. -/
example : WellFormed ((1, [], 2, []) : InducedSubgraphIsomorphismInstance) ∧
    inducedSubgraphIsomorphismDec
      (bitEncode ((1, [], 2, []) : InducedSubgraphIsomorphismInstance)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [inducedSubgraphIsomorphismDec, bitDecode_bitEncode, too_large_infeasible]

/-- The embedding must be induced: the path `0 - 1 - 2` is a subgraph of the triangle but not an
induced one, since its ends would be adjacent. -/
private theorem path_not_induced_in_triangle :
    ¬ InducedSubgraphIsomorphismFeasible (3, [(0, 1), (1, 2), (0, 2)], 3, [(0, 1), (1, 2)]) := by
  rintro ⟨f, hf, h⟩
  simp only [GraphPattern, GraphHost, adj_iff] at h
  dsimp only at f h
  have tri : ∀ x y : Fin 3, x ≠ y →
      x ≠ y ∧ (((x : ℕ), (y : ℕ)) ∈ [(0, 1), (1, 2), (0, 2)] ∨
        ((y : ℕ), (x : ℕ)) ∈ [(0, 1), (1, 2), (0, 2)]) := by decide
  have h02 := (h 0 2).2 (tri _ _ (hf.ne (by decide)))
  revert h02
  decide

/-- The decision problem rejects the well-formed path pattern in the triangle host. -/
example : WellFormed (3, [(0, 1), (1, 2), (0, 2)], 3, [(0, 1), (1, 2)]) ∧
    inducedSubgraphIsomorphismDec
      (bitEncode (3, [(0, 1), (1, 2), (0, 2)], 3, [(0, 1), (1, 2)])) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [inducedSubgraphIsomorphismDec, bitDecode_bitEncode, path_not_induced_in_triangle]

/-- A host edge listed in both directions draws the same graph, so feasibility alone holds. -/
private theorem doubled_feasible :
    InducedSubgraphIsomorphismFeasible (2, [(0, 1), (1, 0)], 2, [(0, 1)]) := by
  refine ⟨id, Function.injective_id, ?_⟩
  simp only [GraphPattern, GraphHost, adj_iff]
  decide

/-- Well-formedness rejects that doubled host edge, and so does the decision problem. -/
example : ¬ WellFormed (2, [(0, 1), (1, 0)], 2, [(0, 1)]) ∧
    inducedSubgraphIsomorphismDec (bitEncode (2, [(0, 1), (1, 0)], 2, [(0, 1)])) = false := by
  have hw : ¬ WellFormed (2, [(0, 1), (1, 0)], 2, [(0, 1)]) := by unfold WellFormed; decide
  refine ⟨hw, ?_⟩
  simp [inducedSubgraphIsomorphismDec, bitDecode_bitEncode, hw]

/-- Malformed: a pattern loop. -/
example : ¬ WellFormed ((2, [], 2, [(1, 1)]) : InducedSubgraphIsomorphismInstance) := by
  unfold WellFormed; decide

/-- Malformed: a repeated pattern edge. -/
example : ¬ WellFormed ((2, [], 2, [(0, 1), (0, 1)]) : InducedSubgraphIsomorphismInstance) := by
  unfold WellFormed; decide

/-- Malformed: a host endpoint out of range. -/
example : ¬ WellFormed ((2, [(0, 2)], 1, []) : InducedSubgraphIsomorphismInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : inducedSubgraphIsomorphismDec [true] = false := by
  have h : bitDecode (α := InducedSubgraphIsomorphismInstance) [true] = none := rfl
  simp [inducedSubgraphIsomorphismDec, h]

end MetaMathlibExt.Complexity.NPComplete.InducedSubgraphIsomorphism
