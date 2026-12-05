/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThicknessChromaticIndexDefs

namespace MetaMathlibExt.Complexity.NPComplete.ThicknessChromaticIndex

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.EdgeColoring
  (EdgeColoringInstance EdgeColoringFeasible)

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
private abbrev edge (K : ℕ) : EdgeColoringInstance := (2, [(0, 1)], K)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (k : ℕ) (i : EdgeColoringInstance) :
    thicknessChromaticIndexDec k (bitEncode i) = true ↔
      WellFormed k i ∧ EdgeColoringFeasible i := by
  simp [thicknessChromaticIndexDec, bitDecode_bitEncode]

/-- For the thickness bound `1` the single edge takes one color: accepted. -/
example : thicknessChromaticIndexDec 1 (bitEncode (edge 1)) = true := by
  have hw : WellFormed 1 (edge 1) :=
    ⟨by unfold EdgeColoring.WellFormed; decide, thickness_one (by decide), by decide⟩
  have hf : EdgeColoringFeasible (edge 1) := ⟨[0], by decide, by decide, by decide⟩
  simp [thicknessChromaticIndexDec, bitDecode_bitEncode, hw, hf]

/-- A graph with an edge does not have thickness `0`, so for the bound `0` it is malformed. -/
example : ¬ WellFormed 0 (edge 1) := fun h => not_thickness_zero (by decide) h.2.1

/-- The path `0 - 1 - 2` has thickness at most `2`, one edge per class, and its two edges share
a vertex: with one color it is a well-formed no-instance. -/
example : WellFormed 2 ((3, [(0, 1), (1, 2)], 1) : EdgeColoringInstance) ∧
    thicknessChromaticIndexDec 2 (bitEncode ((3, [(0, 1), (1, 2)], 1) : EdgeColoringInstance)) =
      false := by
  have ht : GraphThickness.GraphThicknessFeasible (3, [(0, 1), (1, 2)], 2) := by
    refine ⟨fun e => ⟨e.val, e.isLt⟩, fun c => planar_of_length_le_one ?_⟩
    unfold GraphThickness.edgeClass
    simp only [List.length_map]
    fin_cases c <;> decide
  have hw : WellFormed 2 ((3, [(0, 1), (1, 2)], 1) : EdgeColoringInstance) :=
    ⟨by unfold EdgeColoring.WellFormed; decide, ht, by decide⟩
  have hf : ¬ EdgeColoringFeasible ((3, [(0, 1), (1, 2)], 1) : EdgeColoringInstance) := by
    rintro ⟨c, hlen, hlt, hdist⟩
    have h := hdist 0 (by decide) 1 (by decide) (by decide) (by decide)
    match c, hlen, hlt with
    | [a, b], _, hlt =>
      have ha := hlt a (by simp)
      have hb := hlt b (by simp)
      change a < 1 at ha
      change b < 1 at hb
      simp at h
      omega
  exact ⟨hw, by simp [thicknessChromaticIndexDec, bitDecode_bitEncode, hf]⟩

/-- The bound must be positive. -/
example : ¬ WellFormed 1 (edge 0) := fun h => absurd h.2.2 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example (k : ℕ) : thicknessChromaticIndexDec k [true] = false := by
  have h : bitDecode (α := EdgeColoringInstance) [true] = none := rfl
  simp [thicknessChromaticIndexDec, h]

end MetaMathlibExt.Complexity.NPComplete.ThicknessChromaticIndex
