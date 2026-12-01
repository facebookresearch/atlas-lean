/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:
openai/math, lean/ComparatorChallenges/TriangleFace.lean (3344da59991ed94f9ba711217b29c1d760badfa6).
No copyright holder is stated in the source file.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in lean/formalization.yaml).
-/

module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.EquivFin
public import MathlibExt.Combinatorics.EndpointMapMultigraph

/-!
# Triangle expansion of a labelled multigraph

Remove one vertex of a loopless multigraph and replace it by three tips. The old edge
labels survive, even for parallel edges. The three new edges are indexed by their
opposite tips. This module defines the matching polytope in labelled coordinates and
proves the endpoint and coordinate identities used in the face correspondence.

## References

* OpenAI, `OAI.TriangleFace198.triangle_expansion_face` and its supporting definitions in
  [TriangleFace.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/TriangleFace.lean).
  Here the old endpoint maps and incident/cut API come from `EndpointMapMultigraph`.
-/

@[expose] public section

open scoped BigOperators

namespace EndpointMapMultigraph

variable {V E : Type*}

/-- A labelled edge set is a perfect matching if each vertex has degree one in it. Endpoint
incidences are counted with multiplicity, so a loop cannot be selected. -/
def IsLabelledPerfectMatching (end₁ end₂ : E → V) (M : Finset E) : Prop :=
  ∀ u, degreeWithin end₁ end₂ M u = 1

/-- In a loopless selected edge set, a perfect matching has exactly one edge incident at each
vertex, and conversely. -/
theorem isLabelledPerfectMatching_iff_card_incident {end₁ end₂ : E → V} {M : Finset E}
    (loopless : ∀ e ∈ M, end₁ e ≠ end₂ e) :
    IsLabelledPerfectMatching end₁ end₂ M ↔ ∀ u, (incident end₁ end₂ u M).card = 1 := by
  simp only [IsLabelledPerfectMatching, degreeWithin_eq_card_incident_of_loopless _ _ _ _ loopless]

/-- The real indicator of a finite set of edge identities. -/
noncomputable def labelledEdgeIndicator (M : Finset E) (e : E) : ℝ := by
  classical
  exact if e ∈ M then 1 else 0

/-- The convex hull of labelled perfect-matching indicators in `E → ℝ`. -/
noncomputable def labelledPerfectMatchingPolytope (end₁ end₂ : E → V) : Set (E → ℝ) :=
  convexHull ℝ {x | ∃ M : Finset E, IsLabelledPerfectMatching end₁ end₂ M ∧
    x = labelledEdgeIndicator M}

/-- The intersection of all convex extreme subsets of `P` containing `x`. -/
def minimalConvexFace {A : Type*} [AddCommGroup A] [Module ℝ A]
    (P : Set A) (x : A) : Set A :=
  ⋂₀ {F | Convex ℝ F ∧ IsExtreme ℝ P F ∧ x ∈ F}

namespace TriangleExpansion

variable [Fintype E] (end₁ end₂ : E → V) (v : V)

/-- A labelling of the edges incident at `v` by the three tips of the triangle. -/
structure Labels where
  /-- The bijection between tips and the old edges incident at `v`. -/
  toEquiv : Fin 3 ≃ ↥(incident end₁ end₂ v (Finset.univ : Finset E))

/-- Use a specified bijection between the tips and the incident edges as the labelling. -/
def Labels.ofEquiv (e : Fin 3 ≃ ↥(incident end₁ end₂ v (Finset.univ : Finset E))) :
    Labels end₁ end₂ v := ⟨e⟩

/-- The old edge attached to tip `i`. -/
def edgeAt (labels : Labels end₁ end₂ v) (i : Fin 3) : E := (labels.toEquiv i : E)

/-- A specified bijection assigns the same edge as the labelling it defines. -/
@[simp] theorem edgeAt_ofEquiv
    (e : Fin 3 ≃ ↥(incident end₁ end₂ v (Finset.univ : Finset E))) (i : Fin 3) :
    edgeAt end₁ end₂ v (Labels.ofEquiv end₁ end₂ v e) i = (e i : E) := rfl

/-- A vertex incident to exactly three labelled edges has an incident-edge labelling. -/
noncomputable def labelsOfCard
    (h : (incident end₁ end₂ v (Finset.univ : Finset E)).card = 3) : Labels end₁ end₂ v :=
  ⟨Fintype.equivOfCardEq (by rw [Fintype.card_coe, h]; rfl)⟩

/-- The new vertex type keeps each vertex other than `v` and adds three tips. -/
abbrev Vertex := {u : V // u ≠ v} ⊕ Fin 3

/-- Collapse each tip to the removed vertex and keep every other vertex. -/
def collapse : Vertex v → V := Sum.elim Subtype.val (fun _ => v)

/-- An incident edge's tip, with a default used only for nonincident edges. -/
noncomputable def tipOfEdge (labels : Labels end₁ end₂ v) (e : E) : Fin 3 := by
  classical
  exact if h : e ∈ incident end₁ end₂ v (Finset.univ : Finset E) then
    labels.toEquiv.symm ⟨e, h⟩ else 0

/-- The edge named at a tip is assigned to that tip. -/
@[simp] theorem tipOfEdge_label (labels : Labels end₁ end₂ v) (i : Fin 3) :
    tipOfEdge end₁ end₂ v labels (edgeAt end₁ end₂ v labels i) = i := by
  classical
  unfold edgeAt
  simp only [tipOfEdge, dite_eq_left (labels.toEquiv i).property]
  exact labels.toEquiv.symm_apply_apply i

/-- Attach the old endpoint `v` to tip `i`; keep all other old endpoints. -/
def reattach [DecidableEq V] (i : Fin 3) (u : V) : Vertex v :=
  if h : u = v then Sum.inr i else Sum.inl ⟨u, h⟩

/-- Collapsing a reattached endpoint recovers the original endpoint. -/
@[simp] theorem collapse_reattach [DecidableEq V] (i : Fin 3) (u : V) :
    collapse v (reattach v i u) = u := by
  by_cases h : u = v <;> simp [collapse, reattach, h]

/-- The first endpoint: reattach old edges, and start side `i` at tip `i + 1`. -/
noncomputable def first [DecidableEq V] (labels : Labels end₁ end₂ v) :
    E ⊕ Fin 3 → Vertex v :=
  Sum.elim (fun e => reattach v (tipOfEdge end₁ end₂ v labels e) (end₁ e))
    (fun i => Sum.inr (i + 1))

/-- The second endpoint: reattach old edges, and end side `i` at tip `i + 2`. -/
noncomputable def second [DecidableEq V] (labels : Labels end₁ end₂ v) :
    E ⊕ Fin 3 → Vertex v :=
  Sum.elim (fun e => reattach v (tipOfEdge end₁ end₂ v labels e) (end₂ e))
    (fun i => Sum.inr (i + 2))

/-- An old edge with first endpoint `v` has its first endpoint at the assigned tip. -/
@[simp] theorem first_old_of_eq [DecidableEq V] (labels : Labels end₁ end₂ v) {e : E}
    (h : end₁ e = v) :
    first end₁ end₂ v labels (Sum.inl e) = Sum.inr (tipOfEdge end₁ end₂ v labels e) := by
  simp [first, reattach, h]

/-- An old edge with second endpoint `v` has its second endpoint at the assigned tip. -/
@[simp] theorem second_old_of_eq [DecidableEq V] (labels : Labels end₁ end₂ v) {e : E}
    (h : end₂ e = v) :
    second end₁ end₂ v labels (Sum.inl e) = Sum.inr (tipOfEdge end₁ end₂ v labels e) := by
  simp [second, reattach, h]

/-- The first endpoint of the side opposite tip `i` is tip `i + 1`. -/
@[simp] theorem first_side [DecidableEq V] (labels : Labels end₁ end₂ v) (i : Fin 3) :
    first end₁ end₂ v labels (Sum.inr i) = Sum.inr (i + 1) := rfl

/-- The second endpoint of the side opposite tip `i` is tip `i + 2`. -/
@[simp] theorem second_side [DecidableEq V] (labels : Labels end₁ end₂ v) (i : Fin 3) :
    second end₁ end₂ v labels (Sum.inr i) = Sum.inr (i + 2) := rfl

/-- The expansion of a loopless graph is loopless. -/
theorem first_ne_second [DecidableEq V] (labels : Labels end₁ end₂ v)
    (h : ∀ e, end₁ e ≠ end₂ e) (e : E ⊕ Fin 3) :
    first end₁ end₂ v labels e ≠ second end₁ end₂ v labels e := by
  intro he
  cases e with
  | inl e => exact h e (by simpa [first, second] using congrArg (collapse v) he)
  | inr i =>
    have hi : ∀ j : Fin 3, j + 1 ≠ j + 2 := by decide
    exact hi i (Sum.inr.inj he)

/-- The vertex set consisting of the three new tips. -/
def tips : Finset (Vertex v) :=
  (Finset.univ : Finset (Fin 3)).map ⟨Sum.inr, Sum.inr_injective⟩

/-- A new tip belongs to the vertex set of the triangle. -/
@[simp] theorem inr_mem_tips (i : Fin 3) : Sum.inr i ∈ tips v := by
  exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩

/-- A surviving old vertex does not belong to the vertex set of the triangle. -/
@[simp] theorem inl_not_mem_tips (u : {u : V // u ≠ v}) : Sum.inl u ∉ tips v := by
  intro h
  obtain ⟨i, _, h'⟩ := Finset.mem_map.mp h
  change Sum.inr i = Sum.inl u at h'
  cases h'

private theorem reattach_mem_tips_iff [DecidableEq V] (i : Fin 3) (u : V) :
    reattach v i u ∈ tips v ↔ u = v := by
  by_cases h : u = v <;> simp [reattach, h]

/-- In a loopless multigraph, an old edge crosses the triangle boundary exactly when it was
incident to `v`. -/
theorem inl_mem_cut_tips_iff [DecidableEq V] (labels : Labels end₁ end₂ v)
    (loopless : ∀ e, end₁ e ≠ end₂ e) (e : E) :
    Sum.inl e ∈ cut (first end₁ end₂ v labels) (second end₁ end₂ v labels) (tips v) ↔
      e ∈ incident end₁ end₂ v (Finset.univ : Finset E) := by
  rw [mem_cut, mem_incident]
  change ((reattach v (tipOfEdge end₁ end₂ v labels e) (end₁ e) ∈ tips v) ≠
    (reattach v (tipOfEdge end₁ end₂ v labels e) (end₂ e) ∈ tips v)) ↔ _
  simp only [reattach_mem_tips_iff, Finset.mem_univ, true_and]
  by_cases h₁ : end₁ e = v
  · have h₂ : end₂ e ≠ v := fun he => loopless e (h₁.trans he.symm)
    simp [h₁, h₂]
  · by_cases h₂ : end₂ e = v <;> simp [h₁, h₂]

/-- A new side lies wholly inside the triangle, so it does not cross the boundary. -/
@[simp] theorem inr_not_mem_cut_tips [DecidableEq V] (labels : Labels end₁ end₂ v) (i : Fin 3) :
    Sum.inr i ∉ cut (first end₁ end₂ v labels) (second end₁ end₂ v labels) (tips v) := by
  simp [mem_cut]

/-- Extend an old coordinate vector by giving side `i` the coordinate of the edge at tip `i`. -/
def extend (labels : Labels end₁ end₂ v) (x : E → ℝ) : E ⊕ Fin 3 → ℝ :=
  Sum.elim x (fun i => x (edgeAt end₁ end₂ v labels i))

/-- Restrict a vector to the coordinates of the old edge identities. -/
def restrict (y : E ⊕ Fin 3 → ℝ) : E → ℝ := fun e => y (Sum.inl e)

/-- The coordinate extension preserves every old edge coordinate. -/
@[simp] theorem extend_old (labels : Labels end₁ end₂ v) (x : E → ℝ) (e : E) :
    extend end₁ end₂ v labels x (Sum.inl e) = x e := rfl

/-- The coordinate of the side opposite tip `i` is copied from the edge at tip `i`. -/
@[simp] theorem extend_side (labels : Labels end₁ end₂ v) (x : E → ℝ) (i : Fin 3) :
    extend end₁ end₂ v labels x (Sum.inr i) = x (edgeAt end₁ end₂ v labels i) := rfl

/-- Restriction is a left inverse of extension on every vector, not just the polytope. -/
@[simp] theorem restrict_extend (labels : Labels end₁ end₂ v) (x : E → ℝ) :
    restrict (extend end₁ end₂ v labels x) = x := rfl

/-- The extension of a constant vector is constant, whether or not it is a matching marginal. -/
theorem extend_constant (labels : Labels end₁ end₂ v) (a : ℝ) :
    extend end₁ end₂ v labels (fun _ => a) = fun _ => a := by
  funext e
  cases e <;> rfl

/-- The cut-one part of the expanded labelled perfect-matching polytope. -/
noncomputable def cutOne [DecidableEq V] (labels : Labels end₁ end₂ v) :
    Set (E ⊕ Fin 3 → ℝ) :=
  {y | y ∈ labelledPerfectMatchingPolytope (first end₁ end₂ v labels)
      (second end₁ end₂ v labels) ∧
    (∑ e ∈ cut (first end₁ end₂ v labels) (second end₁ end₂ v labels) (tips v), y e) = 1}

/-- Membership in the cut-one face means belonging to the expanded polytope and having cut mass
one. -/
theorem mem_cutOne_iff [DecidableEq V] (labels : Labels end₁ end₂ v) (y : E ⊕ Fin 3 → ℝ) :
    y ∈ cutOne end₁ end₂ v labels ↔
      y ∈ labelledPerfectMatchingPolytope (first end₁ end₂ v labels)
        (second end₁ end₂ v labels) ∧
      (∑ e ∈ cut (first end₁ end₂ v labels) (second end₁ end₂ v labels) (tips v), y e) = 1 :=
  Iff.rfl

end TriangleExpansion

end EndpointMapMultigraph
