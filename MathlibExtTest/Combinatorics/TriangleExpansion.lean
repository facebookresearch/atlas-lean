/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.TriangleExpansion
import Mathlib.Tactic.NormNum

/-! Triangle expansion of a two-vertex multigraph with three parallel edges. -/

open EndpointMapMultigraph EndpointMapMultigraph.TriangleExpansion

-- Use only the public equations, rather than unfolding these imported definitions.
attribute [local irreducible] IsLabelledPerfectMatching incident degreeWithin cut
  Labels.ofEquiv edgeAt tipOfEdge reattach first second tips extend restrict cutOne

private abbrev left : Fin 3 → Fin 2 := fun _ => 0
private abbrev right : Fin 3 → Fin 2 := fun _ => 1

private theorem looplessLeft (i : Fin 3) : left i ≠ right i :=
  show (0 : Fin 2) ≠ 1 from by decide

private theorem looplessRight (i : Fin 3) : right i ≠ left i :=
  show (1 : Fin 2) ≠ 0 from by decide

private noncomputable def labelsFor (a b : Fin 3 → Fin 2)
    (incident_all : ∀ i, i ∈ incident a b 0 (Finset.univ : Finset (Fin 3))) : Labels a b 0 :=
  Labels.ofEquiv a b 0
    { toFun := fun i => ⟨i, incident_all i⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext rfl }

private theorem labelsFor_edge (a b : Fin 3 → Fin 2)
    (incident_all : ∀ i, i ∈ incident a b 0 (Finset.univ : Finset (Fin 3))) (i : Fin 3) :
    edgeAt a b 0 (labelsFor a b incident_all) i = i := by
  rw [labelsFor, edgeAt_ofEquiv]
  rfl

private theorem incidenceLeft (i : Fin 3) : i ∈ incident left right 0 Finset.univ :=
  (mem_incident left right 0 _ i).mpr ⟨Finset.mem_univ i, Or.inl rfl⟩

private theorem incidenceRight (i : Fin 3) : i ∈ incident right left 0 Finset.univ :=
  (mem_incident right left 0 _ i).mpr ⟨Finset.mem_univ i, Or.inr rfl⟩

private noncomputable abbrev labelsLeft := labelsFor left right incidenceLeft
private noncomputable abbrev labelsRight := labelsFor right left incidenceRight

/-- Exactly one labelled parallel edge is enough to match both vertices. -/
example : IsLabelledPerfectMatching left right ({1} : Finset (Fin 3)) := by
  apply (isLabelledPerfectMatching_iff_card_incident (fun e _ => looplessLeft e)).mpr
  intro u
  have hu : u = 0 ∨ u = 1 := (by decide : ∀ u : Fin 2, u = 0 ∨ u = 1) u
  have hs : incident left right u ({1} : Finset (Fin 3)) = {1} := by
    ext e
    rw [mem_incident]
    rcases hu with rfl | rfl <;> simp
  rw [hs, Finset.card_singleton]

/-- A first endpoint at the removed vertex follows its edge's label. -/
example (i : Fin 3) : first left right 0 labelsLeft (Sum.inl i) = Sum.inr i := by
  have h := tipOfEdge_label left right 0 labelsLeft i
  rw [labelsFor_edge] at h
  rw [first_old_of_eq left right 0 labelsLeft (rfl : left i = 0), h]

/-- The same reattachment works when it is the second endpoint at the removed vertex. -/
example (i : Fin 3) : second right left 0 labelsRight (Sum.inl i) = Sum.inr i := by
  have h := tipOfEdge_label right left 0 labelsRight i
  rw [labelsFor_edge] at h
  rw [second_old_of_eq right left 0 labelsRight (rfl : left i = 0), h]

/-- The side opposite tip zero joins tips one and two. -/
example : first left right 0 labelsLeft (Sum.inr 0) = Sum.inr 1 ∧
    second left right 0 labelsLeft (Sum.inr 0) = Sum.inr 2 :=
  ⟨first_side left right 0 labelsLeft 0, second_side left right 0 labelsLeft 0⟩

/-- Every edge in the expanded fixture has distinct endpoints. -/
example (e : Fin 3 ⊕ Fin 3) :
    first right left 0 labelsRight e ≠ second right left 0 labelsRight e :=
  first_ne_second right left 0 labelsRight looplessRight e

/-- The three old edges, and no new sides, cross the boundary of the triangle. -/
example :
    cut (first right left 0 labelsRight) (second right left 0 labelsRight) (tips (0 : Fin 2)) =
      (Finset.univ : Finset (Fin 3)).map ⟨Sum.inl, Sum.inl_injective⟩ := by
  ext e
  rcases e with i | i
  · rw [inl_mem_cut_tips_iff right left 0 labelsRight looplessRight]
    exact iff_of_true (incidenceRight i) (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  · simp

/-- A vector of cut mass zero does not belong to the cut-one face. -/
example : (fun _ => 0) ∉ cutOne right left 0 labelsRight := by
  intro h
  have hm := ((mem_cutOne_iff right left 0 labelsRight (fun _ => 0)).mp h).2
  simp at hm

/-- The expansion preserves different coordinates for edges with identical old endpoints. -/
example : extend left right 0 labelsLeft (fun i => (i.val : ℝ)) (Sum.inr 1) = 1 ∧
    extend left right 0 labelsLeft (fun i => (i.val : ℝ)) (Sum.inr 2) = 2 := by
  constructor <;> simp only [extend_side, labelsFor_edge] <;> norm_num

/-- Independently check the constant `1/3` coordinates using the two coordinate equations. -/
example (e : Fin 3 ⊕ Fin 3) : extend left right 0 labelsLeft (fun _ => (1 / 3 : ℝ)) e = 1 / 3 := by
  cases e with
  | inl i => exact extend_old left right 0 labelsLeft (fun _ => 1 / 3) i
  | inr i => exact extend_side left right 0 labelsLeft (fun _ => 1 / 3) i

/-- The constant-vector API also works on the labelled fixture. -/
example : extend left right 0 labelsLeft (fun _ => (1 / 3 : ℝ)) = fun _ => 1 / 3 :=
  extend_constant left right 0 labelsLeft (1 / 3)
