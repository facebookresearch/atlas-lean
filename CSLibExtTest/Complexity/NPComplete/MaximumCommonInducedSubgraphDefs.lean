/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaximumCommonInducedSubgraphDefs

namespace MetaMathlibExt.Complexity.NPComplete.MaximumCommonInducedSubgraph

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Adjacency in an edge-list graph, as a decidable condition on the list. -/
private theorem adj_iff (n : ℕ) (es : List (ℕ × ℕ)) (a b : Fin n) :
    (Cslib.Complexity.Karp.edgeGraph n es).Adj a b ↔
      a ≠ b ∧ (((a : ℕ), (b : ℕ)) ∈ es ∨ ((b : ℕ), (a : ℕ)) ∈ es) := by
  simp [Cslib.Complexity.Karp.edgeGraph]

/-- The identity from all vertices of one graph to all vertices of a graph on as many. -/
private def idAll (n : ℕ) : ↥(Finset.univ : Finset (Fin n)) → ↥(Finset.univ : Finset (Fin n)) :=
  fun a => ⟨a.1, Finset.mem_univ _⟩

/-- `idAll` is a bijection. -/
private theorem idAll_bijective (n : ℕ) : Function.Bijective (idAll n) :=
  ⟨fun _ _ h => Subtype.ext (congrArg Subtype.val h), fun b => ⟨⟨b.1, Finset.mem_univ _⟩, rfl⟩⟩

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : MaximumCommonInducedSubgraphInstance) :
    maximumCommonInducedSubgraphDec (bitEncode i) = true ↔
      WellFormed i ∧ MaximumCommonInducedSubgraphFeasible i := by
  simp [maximumCommonInducedSubgraphDec, bitDecode_bitEncode]

/-- Two copies of the edge share both vertices as a common induced subgraph. -/
private theorem edges_feasible :
    MaximumCommonInducedSubgraphFeasible ((2, [(0, 1)], 2, [(0, 1)], 2) :
      MaximumCommonInducedSubgraphInstance) :=
  ⟨Finset.univ, Finset.univ, by simp, rfl, idAll 2, idAll_bijective 2, fun _ _ => Iff.rfl⟩

/-- The decision problem accepts two copies of the edge with bound `2`. -/
example : maximumCommonInducedSubgraphDec
    (bitEncode ((2, [(0, 1)], 2, [(0, 1)], 2) : MaximumCommonInducedSubgraphInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], 2, [(0, 1)], 2) : MaximumCommonInducedSubgraphInstance) := by
    unfold WellFormed; decide
  simp [maximumCommonInducedSubgraphDec, bitDecode_bitEncode, hw, edges_feasible]

/-- The common subgraph must be induced: the path `0 - 1 - 2` and the triangle share all three
vertices only if the ends of the path were adjacent. -/
private theorem path_triangle_infeasible :
    ¬ MaximumCommonInducedSubgraphFeasible ((3, [(0, 1), (1, 2)], 3, [(0, 1), (1, 2), (2, 0)], 3) :
      MaximumCommonInducedSubgraphInstance) := by
  rintro ⟨A, B, hA, -, f, hf, h⟩
  obtain rfl : A = Finset.univ :=
    Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by simpa using hA))
  have tri : ∀ x y : Fin 3, x ≠ y →
      x ≠ y ∧ (((x : ℕ), (y : ℕ)) ∈ [(0, 1), (1, 2), (2, 0)] ∨
        ((y : ℕ), (x : ℕ)) ∈ [(0, 1), (1, 2), (2, 0)]) := by decide
  have hne : (f ⟨0, Finset.mem_univ _⟩ : Fin 3) ≠ f ⟨2, Finset.mem_univ _⟩ := fun e =>
    absurd (congrArg Subtype.val (hf.1 (Subtype.ext e))) (by decide)
  have h02 := (h ⟨0, Finset.mem_univ _⟩ ⟨2, Finset.mem_univ _⟩).2
  simp only [GraphFirst, GraphSecond, adj_iff] at h02
  exact absurd (h02 (tri _ _ hne)) (by decide)

/-- The decision problem rejects the well-formed path and triangle with bound `3`. -/
example : WellFormed ((3, [(0, 1), (1, 2)], 3, [(0, 1), (1, 2), (2, 0)], 3) :
      MaximumCommonInducedSubgraphInstance) ∧
    maximumCommonInducedSubgraphDec (bitEncode ((3, [(0, 1), (1, 2)], 3,
      [(0, 1), (1, 2), (2, 0)], 3) : MaximumCommonInducedSubgraphInstance)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [maximumCommonInducedSubgraphDec, bitDecode_bitEncode, path_triangle_infeasible]

/-- The bound is not constrained, and bound `0` is met by the empty common subgraph. -/
example : WellFormed ((1, [], 1, [], 0) : MaximumCommonInducedSubgraphInstance) ∧
    MaximumCommonInducedSubgraphFeasible ((1, [], 1, [], 0) :
      MaximumCommonInducedSubgraphInstance) :=
  ⟨by unfold WellFormed; decide,
    ⟨∅, ∅, le_rfl, rfl, fun a => (Finset.notMem_empty _ a.2).elim,
      ⟨fun a => (Finset.notMem_empty _ a.2).elim, fun b => (Finset.notMem_empty _ b.2).elim⟩,
      fun a => (Finset.notMem_empty _ a.2).elim⟩⟩

/-- An edge listed in both directions draws the same graph, so feasibility alone holds. -/
private theorem doubled_feasible :
    MaximumCommonInducedSubgraphFeasible ((2, [(0, 1), (1, 0)], 2, [(0, 1)], 2) :
      MaximumCommonInducedSubgraphInstance) := by
  refine ⟨Finset.univ, Finset.univ, by simp, rfl, idAll 2, idAll_bijective 2, fun a b => ?_⟩
  simp only [GraphFirst, GraphSecond, adj_iff, idAll]
  revert a b
  decide

/-- Well-formedness rejects the doubled edge, and so does the decision problem. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)], 2, [(0, 1)], 2) :
      MaximumCommonInducedSubgraphInstance) ∧
    maximumCommonInducedSubgraphDec (bitEncode ((2, [(0, 1), (1, 0)], 2, [(0, 1)], 2) :
      MaximumCommonInducedSubgraphInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1), (1, 0)], 2, [(0, 1)], 2) :
      MaximumCommonInducedSubgraphInstance) := by
    unfold WellFormed; decide
  exact ⟨hw, by simp [maximumCommonInducedSubgraphDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : maximumCommonInducedSubgraphDec [true] = false := by
  have h : bitDecode (α := MaximumCommonInducedSubgraphInstance) [true] = none := rfl
  simp [maximumCommonInducedSubgraphDec, h]

end MetaMathlibExt.Complexity.NPComplete.MaximumCommonInducedSubgraph
