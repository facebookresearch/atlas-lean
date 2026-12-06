/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CutIntoConnectedComponentsBoundedSizeDefs

namespace MetaMathlibExt.Complexity.NPComplete.CutIntoConnectedComponentsBoundedSize

open GraphColoring (GraphColoringInstance Graph)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GraphColoringInstance) :
    cutIntoConnectedComponentsBoundedSizeDec (bitEncode i) = true ↔
      WellFormed i ∧ CutIntoConnectedComponentsBoundedSizeFeasible i := by
  simp [cutIntoConnectedComponentsBoundedSizeDec, bitDecode_bitEncode]

/-- The star with centre `0` and leaves `1, 2, 3`, with part size bound `2`. -/
private abbrev star : GraphColoringInstance := (4, [(0, 1), (0, 2), (0, 3)], 2)

/-- A one-vertex induced subgraph is connected. -/
private theorem induce_singleton_connected {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n) :
    (G.induce ((({a} : Finset (Fin n)) : Set (Fin n)))).Connected := by
  have h : ∀ x : ↥((({a} : Finset (Fin n)) : Set (Fin n))), x = ⟨a, by simp⟩ := fun x =>
    Subtype.ext (by simpa using x.2)
  have : Nonempty ↥((({a} : Finset (Fin n)) : Set (Fin n))) := ⟨⟨a, by simp⟩⟩
  exact ⟨fun u v => by rw [h u, h v]⟩

/-- In a graph without edges, reachable vertices are equal. -/
private theorem reachable_eq {V : Type} {H : SimpleGraph V} (h : ∀ x y, ¬ H.Adj x y) {u v : V}
    (r : H.Reachable u v) : u = v := by
  obtain ⟨p⟩ := r
  cases p with
  | nil => rfl
  | cons ha _ => exact absurd ha (h _ _)

/-- Splitting an edge into its two endpoints gives two connected parts of size `1`. -/
private theorem edge_feasible :
    CutIntoConnectedComponentsBoundedSizeFeasible ((2, [(0, 1)], 1) : GraphColoringInstance) := by
  have hc : ({0}ᶜ : Finset (Fin 2)) = {1} := by decide
  refine ⟨{0}, by decide, by decide, induce_singleton_connected _ _, ?_⟩
  rw [hc]
  exact induce_singleton_connected _ _

/-- The decision problem accepts the edge with bound `1`. -/
example : cutIntoConnectedComponentsBoundedSizeDec
    (bitEncode ((2, [(0, 1)], 1) : GraphColoringInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], 1) : GraphColoringInstance) := by
    unfold WellFormed GraphColoring.WellFormed; decide
  simp [cutIntoConnectedComponentsBoundedSizeDec, bitDecode_bitEncode, hw, edge_feasible]

/-- Two parts of size two in the star leave two leaves together, which are not connected. -/
private theorem star_infeasible : ¬ CutIntoConnectedComponentsBoundedSizeFeasible star := by
  rintro ⟨V₁, h₁, h₂, c₁, c₂⟩
  have key : ∀ S : Finset (Fin 4), S.card ≤ 2 → Sᶜ.card ≤ 2 →
      (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ (0 : Fin 4) ∉ S) ∨
        (∃ a ∈ Sᶜ, ∃ b ∈ Sᶜ, a ≠ b ∧ (0 : Fin 4) ∉ Sᶜ) := by
    decide
  have leaves : ∀ u v : Fin 4, u ≠ 0 → v ≠ 0 → ¬ (Graph star).Adj u v := by
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    decide
  have noEdge : ∀ T : Finset (Fin 4), (0 : Fin 4) ∉ T →
      ∀ x y : ↥((T : Set (Fin 4))), ¬ ((Graph star).induce (T : Set (Fin 4))).Adj x y := by
    intro T hT x y hxy
    exact leaves x y (fun e => hT (e ▸ x.2)) (fun e => hT (e ▸ y.2)) hxy
  rcases key V₁ h₁ h₂ with ⟨a, ha, b, hb, hab, h0⟩ | ⟨a, ha, b, hb, hab, h0⟩
  · exact hab (congrArg Subtype.val
      (reachable_eq (noEdge _ h0) (c₁.preconnected ⟨a, ha⟩ ⟨b, hb⟩)))
  · exact hab (congrArg Subtype.val
      (reachable_eq (noEdge _ h0) (c₂.preconnected ⟨a, ha⟩ ⟨b, hb⟩)))

/-- The decision problem rejects the well-formed star with bound `2`. -/
example : WellFormed star ∧ cutIntoConnectedComponentsBoundedSizeDec (bitEncode star) = false := by
  refine ⟨by unfold WellFormed GraphColoring.WellFormed; decide, ?_⟩
  simp [cutIntoConnectedComponentsBoundedSizeDec, bitDecode_bitEncode, star_infeasible]

/-- Well-formedness requires `n ≤ 2 K`: three vertices with bound `1` are malformed. -/
example : ¬ WellFormed ((3, [], 1) : GraphColoringInstance) := by
  unfold WellFormed GraphColoring.WellFormed; decide

/-- The edge listed in both directions splits the same way, but it is malformed. -/
example : CutIntoConnectedComponentsBoundedSizeFeasible
      ((2, [(0, 1), (1, 0)], 1) : GraphColoringInstance) ∧
    ¬ WellFormed ((2, [(0, 1), (1, 0)], 1) : GraphColoringInstance) := by
  have hc : ({0}ᶜ : Finset (Fin 2)) = {1} := by decide
  refine ⟨⟨{0}, by decide, by decide, induce_singleton_connected _ _, ?_⟩,
    by unfold WellFormed GraphColoring.WellFormed; decide⟩
  rw [hc]
  exact induce_singleton_connected _ _

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : cutIntoConnectedComponentsBoundedSizeDec [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [cutIntoConnectedComponentsBoundedSizeDec, h]

end MetaMathlibExt.Complexity.NPComplete.CutIntoConnectedComponentsBoundedSize
