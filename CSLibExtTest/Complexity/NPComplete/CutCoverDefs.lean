/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CutCoverDefs

namespace MetaMathlibExt.Complexity.NPComplete.CutCover

open GraphColoring (GraphColoringInstance Graph WellFormed)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GraphColoringInstance) :
    cutCoverDec (bitEncode i) = true ↔ WellFormed i ∧ CutCoverFeasible i := by
  simp [cutCoverDec, bitDecode_bitEncode]

/-- The triangle on `0, 1, 2` with `K` cuts. -/
private abbrev triangle (K : ℕ) : GraphColoringInstance := (3, [(0, 1), (1, 2), (0, 2)], K)

/-- The cuts `{0}` and `{1}` cross every edge of the triangle. -/
private theorem triangle2_feasible : CutCoverFeasible (triangle 2) := by
  refine ⟨2, le_rfl, fun j => if (j : ℕ) = 0 then {0} else {1}, fun u v h => ?_⟩
  revert u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  decide

/-- The decision problem accepts the triangle with two cuts. -/
example : cutCoverDec (bitEncode (triangle 2)) = true := by
  have hw : WellFormed (triangle 2) := by unfold WellFormed; decide
  simp [cutCoverDec, bitDecode_bitEncode, hw, triangle2_feasible]

/-- One cut is bipartite, so it misses an edge of the triangle. -/
private theorem triangle1_infeasible : ¬ CutCoverFeasible (triangle 1) := by
  rintro ⟨m, hm, V, h⟩
  have a01 : (Graph (triangle 1)).Adj 0 1 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have a12 : (Graph (triangle 1)).Adj 1 2 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have a02 : (Graph (triangle 1)).Adj 0 2 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  obtain ⟨j, hj⟩ := h 0 1 a01
  obtain ⟨j₁, hj₁⟩ := h 1 2 a12
  obtain ⟨j₂, hj₂⟩ := h 0 2 a02
  have e₁ : j₁ = j := Fin.ext (by have := j.2; have := j₁.2; change m ≤ 1 at hm; omega)
  have e₂ : j₂ = j := Fin.ext (by have := j.2; have := j₂.2; change m ≤ 1 at hm; omega)
  subst e₁ e₂
  have key : ∀ S : Finset (Fin 3), ¬ (((0 ∈ S ∧ 1 ∉ S) ∨ (0 ∉ S ∧ 1 ∈ S)) ∧
      ((1 ∈ S ∧ 2 ∉ S) ∨ (1 ∉ S ∧ 2 ∈ S)) ∧ ((0 ∈ S ∧ 2 ∉ S) ∨ (0 ∉ S ∧ 2 ∈ S))) := by
    decide
  exact key _ ⟨hj, hj₁, hj₂⟩

/-- The decision problem rejects the well-formed triangle with one cut. -/
example : WellFormed (triangle 1) ∧ cutCoverDec (bitEncode (triangle 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [cutCoverDec, bitDecode_bitEncode, triangle1_infeasible]

/-- The bound is not constrained: an edgeless graph is covered by zero cuts and accepted. -/
example : cutCoverDec (bitEncode ((1, [], 0) : GraphColoringInstance)) = true := by
  have hw : WellFormed ((1, [], 0) : GraphColoringInstance) := by unfold WellFormed; decide
  have hf : CutCoverFeasible ((1, [], 0) : GraphColoringInstance) :=
    ⟨0, le_rfl, fun j => j.elim0, fun u v h => by
      simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h⟩
  simp [cutCoverDec, bitDecode_bitEncode, hw, hf]

/-- An edge listed in both directions is covered by one cut, but malformed. -/
example : CutCoverFeasible ((2, [(0, 1), (1, 0)], 1) : GraphColoringInstance) ∧
    ¬ WellFormed ((2, [(0, 1), (1, 0)], 1) : GraphColoringInstance) := by
  refine ⟨⟨1, le_rfl, fun _ => {0}, fun u v h => ⟨0, ?_⟩⟩, by unfold WellFormed; decide⟩
  revert u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : cutCoverDec [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [cutCoverDec, h]

end MetaMathlibExt.Complexity.NPComplete.CutCover
