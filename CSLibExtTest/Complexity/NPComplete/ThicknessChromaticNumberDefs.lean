/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThicknessChromaticNumberDefs

namespace MetaMathlibExt.Complexity.NPComplete.ThicknessChromaticNumber

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring
  (GraphColoringInstance GraphColoringFeasible)

/-- A graph with at most one listed edge is planar: put vertex `v` at `(v, 0)`. -/
private theorem planar_of_length_le_one {n : ℕ} {es : List (ℕ × ℕ)} (h : es.length ≤ 1) :
    (Cslib.Complexity.Karp.edgeGraph n es).IsPlanar := by
  right
  refine ⟨fun v => (((v : ℕ) : ℝ), 0), ?_, ?_, ?_⟩
  · intro a b hab
    simp only [Prod.mk.injEq, and_true, Nat.cast_inj] at hab
    exact Fin.ext hab
  · intro v w hvw e
    simp only [Prod.mk.injEq, and_true, Nat.cast_inj] at e
    exact hvw.ne (Fin.ext e)
  · intro v w x y h₁ h₂ hne
    exfalso
    apply hne
    simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h₁ h₂
    rcases es with _ | ⟨e, _ | ⟨e', es⟩⟩
    · simp at h₁
    · simp only [List.mem_singleton] at h₁ h₂
      obtain ⟨-, h₁ | h₁⟩ := h₁ <;> obtain ⟨-, h₂ | h₂⟩ := h₂ <;> rw [← h₂] at h₁ <;>
        simp only [Prod.mk.injEq] at h₁ <;> obtain ⟨h₃, h₄⟩ := h₁ <;>
        rw [Fin.ext h₃, Fin.ext h₄] <;> first | rfl | exact Set.pair_comm _ _
    · simp at h

/-- With one class, a graph with at most one listed edge has thickness at most `1`. -/
private theorem thickness_one {n : ℕ} {es : List (ℕ × ℕ)} (h : es.length ≤ 1) :
    GraphThickness.GraphThicknessFeasible (n, es, 1) :=
  ⟨fun _ => 0, fun _ => planar_of_length_le_one (by
    unfold GraphThickness.edgeClass
    simp only [List.length_map]
    exact (List.length_filter_le _ _).trans (by simpa using h))⟩

/-- A graph with an edge has no assignment of its edges to `0` classes. -/
private theorem not_thickness_zero {n : ℕ} {es : List (ℕ × ℕ)} (h : 0 < es.length) :
    ¬ GraphThickness.GraphThicknessFeasible (n, es, 0) := fun ⟨f, _⟩ => (f ⟨0, h⟩).elim0

/-- A graph with no edge has thickness `0`: there is nothing to assign. -/
private theorem thickness_zero_nil (n : ℕ) :
    GraphThickness.GraphThicknessFeasible (n, [], 0) := ⟨fun e => e.elim0, fun c => c.elim0⟩

/-- The single edge `{0, 1}` with the bound `K`. -/
private abbrev edge (K : ℕ) : GraphColoringInstance := (2, [(0, 1)], K)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (k : ℕ) (i : GraphColoringInstance) :
    thicknessChromaticNumberDec k (bitEncode i) = true ↔
      WellFormed k i ∧ GraphColoringFeasible i := by
  simp [thicknessChromaticNumberDec, bitDecode_bitEncode]

/-- For the thickness bound `1` the single edge is 2-colorable: accepted. -/
example : thicknessChromaticNumberDec 1 (bitEncode (edge 2)) = true := by
  have hw : WellFormed 1 (edge 2) :=
    ⟨by unfold GraphColoring.WellFormed; decide, thickness_one (by decide), by decide, by decide⟩
  have hf : GraphColoringFeasible (edge 2) := (GraphColoring.Graph (edge 2)).colorable_of_fintype
  simp [thicknessChromaticNumberDec, bitDecode_bitEncode, hw, hf]

/-- One color cannot color an edge: with the bound `1` the single edge is a well-formed
no-instance. -/
example : WellFormed 1 (edge 1) ∧ thicknessChromaticNumberDec 1 (bitEncode (edge 1)) = false := by
  have hw : WellFormed 1 (edge 1) :=
    ⟨by unfold GraphColoring.WellFormed; decide, thickness_one (by decide), by decide, by decide⟩
  have hf : ¬ GraphColoringFeasible (edge 1) := by
    rintro ⟨C⟩
    have h := C.valid (show (GraphColoring.Graph (edge 1)).Adj 0 1 by
      simp [GraphColoring.Graph, Cslib.Complexity.Karp.edgeGraph])
    exact h (Subsingleton.elim _ _)
  exact ⟨hw, by simp [thicknessChromaticNumberDec, bitDecode_bitEncode, hf]⟩

/-- A graph with an edge does not have thickness `0`, so for the bound `0` it is malformed,
while a graph with no edge is well formed. -/
example : ¬ WellFormed 0 (edge 2) ∧ WellFormed 0 ((1, [], 1) : GraphColoringInstance) :=
  ⟨fun h => not_thickness_zero (by decide) h.2.1,
    ⟨by unfold GraphColoring.WellFormed; decide, thickness_zero_nil 1, by decide, by decide⟩⟩

/-- The bound must satisfy `0 < K ≤ n`. -/
example : ¬ WellFormed 1 (edge 0) ∧ ¬ WellFormed 1 (edge 3) :=
  ⟨fun h => absurd h.2.2.1 (by decide), fun h => absurd h.2.2.2 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example (k : ℕ) : thicknessChromaticNumberDec k [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [thicknessChromaticNumberDec, h]

end MetaMathlibExt.Complexity.NPComplete.ThicknessChromaticNumber
