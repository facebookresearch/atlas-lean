/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SteinerTreeThicknessDefs

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeThickness

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.SteinerTree (SteinerTreeInstance SteinerTreeFeasible)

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

/-- The single edge `{0, 1}` of weight `1` with both ends as terminals and the budget `B`. -/
private abbrev edge (B : ℕ) : SteinerTreeInstance := (2, [(0, 1, 1)], [0, 1], B)

private theorem edge_adj : (SteinerTree.Graph (edge 1) (edge 1).2.1).Adj 0 1 := by
  simp [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The edge joins the two terminals within the budget `1`. -/
private theorem edge_feasible : SteinerTreeFeasible (edge 1) := by
  refine ⟨[(0, 1, 1)], List.Sublist.refl _, by decide, by decide, ?_⟩
  intro a ha ha' b hb hb'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact SimpleGraph.Reachable.refl _
  · exact edge_adj.reachable
  · exact edge_adj.symm.reachable
  · exact SimpleGraph.Reachable.refl _

/-- With an edge `{0, 1}` and an isolated vertex `2`, no sublist of the edges joins the
terminals `0` and `2`. -/
private theorem split3_not_feasible :
    ¬ SteinerTreeFeasible ((3, [(0, 1, 1)], [0, 2], 1) : SteinerTreeInstance) := by
  rintro ⟨T, hT, -, -, hreach⟩
  obtain ⟨p⟩ := (hreach 0 (by simp) (by decide) 2 (by simp) (by decide)).symm
  rcases List.sublist_singleton.1 hT with rfl | rfl <;>
    cases p with
    | cons h _ => simp [SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph] at h

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (k : ℕ) (i : SteinerTreeInstance) :
    steinerTreeThicknessDec k (bitEncode i) = true ↔
      WellFormed k i ∧ SteinerTreeFeasible i := by
  simp [steinerTreeThicknessDec, bitDecode_bitEncode]

/-- For the thickness bound `1` the single edge is accepted with the budget `1`. -/
example : steinerTreeThicknessDec 1 (bitEncode (edge 1)) = true := by
  have hw : WellFormed 1 (edge 1) :=
    ⟨by unfold SteinerTree.WellFormed; decide, by decide, thickness_one (by decide), by decide,
      by decide⟩
  simp [steinerTreeThicknessDec, bitDecode_bitEncode, hw, edge_feasible]

/-- The thickness is that of the graph without weights: a graph with an edge does not have
thickness `0`, so for the bound `0` the single edge is malformed. -/
example : ¬ WellFormed 0 (edge 1) := fun h => not_thickness_zero (by decide) h.2.2.1

/-- An isolated terminal cannot be joined: a well-formed no-instance for the bound `1`. -/
example : steinerTreeThicknessDec 1
    (bitEncode ((3, [(0, 1, 1)], [0, 2], 1) : SteinerTreeInstance)) = false := by
  simp [steinerTreeThicknessDec, bitDecode_bitEncode, split3_not_feasible]

/-- Every edge must have weight `1`, and the budget must be positive. -/
example : ¬ WellFormed 1 ((2, [(0, 1, 2)], [0, 1], 2) : SteinerTreeInstance) ∧
    ¬ WellFormed 1 (edge 0) :=
  ⟨fun h => absurd (h.2.1 (0, 1, 2) (by simp)) (by decide), fun h => absurd h.2.2.2.2 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example (k : ℕ) : steinerTreeThicknessDec k [true] = false := by
  have h : bitDecode (α := SteinerTreeInstance) [true] = none := rfl
  simp [steinerTreeThicknessDec, h]

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeThickness
