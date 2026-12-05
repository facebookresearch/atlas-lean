/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThicknessPartitionIntoCliquesDefs

namespace MetaMathlibExt.Complexity.NPComplete.ThicknessPartitionIntoCliques

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliques
  (PartitionIntoCliquesInstance PartitionIntoCliquesFeasible)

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
private abbrev edge (K : ℕ) : PartitionIntoCliquesInstance := (2, [(0, 1)], K)

/-- Two isolated vertices with the bound `K`. -/
private abbrev two (K : ℕ) : PartitionIntoCliquesInstance := (2, [], K)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (k : ℕ) (i : PartitionIntoCliquesInstance) :
    thicknessPartitionIntoCliquesDec k (bitEncode i) = true ↔
      WellFormed k i ∧ PartitionIntoCliquesFeasible i := by
  simp [thicknessPartitionIntoCliquesDec, bitDecode_bitEncode]

/-- For the thickness bound `1` the single edge is one clique: accepted with the bound `1`. -/
example : thicknessPartitionIntoCliquesDec 1 (bitEncode (edge 1)) = true := by
  have hw : WellFormed 1 (edge 1) :=
    ⟨by unfold PartitionIntoCliques.WellFormed; decide, thickness_one (by decide)⟩
  have hf : PartitionIntoCliquesFeasible (edge 1) := by
    refine ⟨1, le_rfl, fun _ => 0, fun j x hx y hy hxy => ?_⟩
    clear hx hy
    show (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]).Adj x y
    simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    revert x y
    decide
  simp [thicknessPartitionIntoCliquesDec, bitDecode_bitEncode, hw, hf]

/-- Two isolated vertices have thickness `0` but are not one clique: with the bound `1` they are
a well-formed no-instance. -/
example : WellFormed 0 (two 1) ∧ thicknessPartitionIntoCliquesDec 0 (bitEncode (two 1)) = false := by
  have hw : WellFormed 0 (two 1) :=
    ⟨by unfold PartitionIntoCliques.WellFormed; decide, thickness_zero_nil 2⟩
  have hf : ¬ PartitionIntoCliquesFeasible (two 1) := by
    rintro ⟨k, hk, c, hc⟩
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => by subst h; exact (c 0).elim0
    have hk1 : k = 1 := by change k ≤ 1 at hk; omega
    subst hk1
    have h := hc 0 (show c 0 = 0 from Subsingleton.elim _ _)
      (show c 1 = 0 from Subsingleton.elim _ _) (by decide)
    simp [PartitionIntoCliques.Graph, Cslib.Complexity.Karp.edgeGraph] at h
  exact ⟨hw, by simp [thicknessPartitionIntoCliquesDec, bitDecode_bitEncode, hf]⟩

/-- A graph with an edge does not have thickness `0`, so for the bound `0` it is malformed. -/
example : ¬ WellFormed 0 (edge 1) := fun h => not_thickness_zero (by decide) h.2

/-- A lone continuation bit decodes to no instance and is rejected. -/
example (k : ℕ) : thicknessPartitionIntoCliquesDec k [true] = false := by
  have h : bitDecode (α := PartitionIntoCliquesInstance) [true] = none := rfl
  simp [thicknessPartitionIntoCliquesDec, h]

end MetaMathlibExt.Complexity.NPComplete.ThicknessPartitionIntoCliques
