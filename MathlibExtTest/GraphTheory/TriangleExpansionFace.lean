/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.TriangleExpansionFace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the triangle-expansion face

The complete graph on four vertices has three perfect matchings. Its triangle expansion
also admits a matching with all three boundary edges, so the cut-one face is proper.
-/

public section

namespace MathlibExtTest.GraphTheory.TriangleExpansionFace

open EndpointMapMultigraph EndpointMapMultigraph.TriangleExpansion
open scoped BigOperators

private def end₁ : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
private def end₂ : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

open scoped Classical in
private theorem loopless : ∀ e, end₁ e ≠ end₂ e := by
  intro e
  fin_cases e <;> decide

open scoped Classical in
private theorem degree_three : degreeWithin end₁ end₂ Finset.univ 0 = 3 := by
  norm_num [degreeWithin, Finset.filter_insert, Finset.filter_singleton, end₁, end₂, Fin.univ_succ]

open scoped Classical in
private theorem matching : IsLabelledPerfectMatching end₁ end₂ {0, 5} := by
  rw [isLabelledPerfectMatching_iff]
  intro u
  fin_cases u <;> simp only [degreeWithin] <;>
    simp_rw [Finset.filter_insert, Finset.filter_singleton] <;>
    norm_num [Finset.filter_insert, Finset.filter_singleton, end₁, end₂]

open scoped Classical in
private theorem second_matching : IsLabelledPerfectMatching end₁ end₂ {1, 4} := by
  rw [isLabelledPerfectMatching_iff]
  intro u
  fin_cases u <;> simp only [degreeWithin] <;>
    simp_rw [Finset.filter_insert, Finset.filter_singleton] <;>
    norm_num [Finset.filter_insert, Finset.filter_singleton, end₁, end₂]

open scoped Classical in
/-- Two distinct matchings of the complete graph retain their coordinates and minimal faces. -/
public theorem matching_images :
    let end₁ : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
    let end₂ : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]
    ∃ labels : Labels end₁ end₂ 0,
    let f := extend end₁ end₂ 0 labels
    let x := labelledEdgeIndicator ({0, 5} : Finset (Fin 6))
    let x' := labelledEdgeIndicator ({1, 4} : Finset (Fin 6))
    let P := labelledPerfectMatchingPolytope end₁ end₂
    let P' := labelledPerfectMatchingPolytope
      (first end₁ end₂ 0 labels) (second end₁ end₂ 0 labels)
    let Q := cutOne end₁ end₂ 0 labels
    f x ∈ Q ∧ f x' ∈ Q ∧ f x ≠ f x' ∧
      P'.minimalConvexFace (f x) = f '' P.minimalConvexFace x ∧
      P'.minimalConvexFace (f x') = f '' P.minimalConvexFace x' ∧
      restrict (f (fun _ => 2)) = (fun _ => 2) ∧
      (∀ y ∈ Q, f (restrict y) = y) ∧
      (∀ e, f x (Sum.inl e) = x e) ∧
      (∀ i, f x (Sum.inr i) = x (edgeAt end₁ end₂ 0 labels i)) ∧
      (∀ e, f (fun _ => (1 / 3 : ℝ)) e = (1 / 3 : ℝ)) ∧
      Convex ℝ Q ∧ IsExtreme ℝ P' Q := by
  obtain ⟨labels, hi, hc, he, hl, hr, ho, hs, hk, hf⟩ :=
    face_correspondence end₁ end₂ 0 loopless degree_three ⟨{0, 5}, matching⟩
  have hx := labelledEdgeIndicator_mem_labelledPerfectMatchingPolytope matching
  have hx' := labelledEdgeIndicator_mem_labelledPerfectMatchingPolytope second_matching
  refine ⟨labels, ?_⟩
  dsimp only
  refine ⟨hi ▸ Set.mem_image_of_mem _ hx, hi ▸ Set.mem_image_of_mem _ hx', ?_,
    hf _ hx, hf _ hx', hl _, hr, ho _, hs _, hk _ (fun _ => rfl), hc, he⟩
  intro h
  have h' := congrArg (fun y => restrict y 0) h
  change labelledEdgeIndicator ({0, 5} : Finset (Fin 6)) 0 =
    labelledEdgeIndicator ({1, 4} : Finset (Fin 6)) 0 at h'
  have hz : labelledEdgeIndicator ({0, 5} : Finset (Fin 6)) 0 = 1 :=
    labelledEdgeIndicator_apply_of_mem (by simp)
  have hz' : labelledEdgeIndicator ({1, 4} : Finset (Fin 6)) 0 = 0 :=
    labelledEdgeIndicator_apply_of_not_mem (by simp)
  rw [hz, hz'] at h'
  norm_num at h'

private def spoke (i : Fin 3) : Fin 6 := ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩

private theorem spoke_incident (i : Fin 3) : spoke i ∈ incident end₁ end₂ 0 Finset.univ := by
  fin_cases i <;> simp [spoke, end₁, end₂]

private theorem incident_lt (e : Fin 6)
    (he : e ∈ incident end₁ end₂ 0 Finset.univ) : e.val < 3 := by
  fin_cases e <;> norm_num [end₁, end₂] at *

private def labels : Labels end₁ end₂ 0 where
  toEquiv :=
    { toFun := fun i => ⟨spoke i, spoke_incident i⟩
      invFun := fun e => ⟨e.val.val, incident_lt e.val e.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext (Fin.ext rfl) }

open scoped Classical in
private theorem three_boundary_matching :
    IsLabelledPerfectMatching (first end₁ end₂ 0 labels) (second end₁ end₂ 0 labels)
      {Sum.inl 0, Sum.inl 1, Sum.inl 2} := by
  have h0 : tipOfEdge end₁ end₂ 0 labels 0 = 0 := tipOfEdge_label end₁ end₂ 0 labels 0
  have h1 : tipOfEdge end₁ end₂ 0 labels 1 = 1 := tipOfEdge_label end₁ end₂ 0 labels 1
  have h2 : tipOfEdge end₁ end₂ 0 labels 2 = 2 := tipOfEdge_label end₁ end₂ 0 labels 2
  rw [isLabelledPerfectMatching_iff]
  intro u
  cases u with
  | inl u =>
    obtain ⟨u, hu⟩ := u
    fin_cases u <;> simp only [degreeWithin] <;>
      simp_rw [Finset.filter_insert, Finset.filter_singleton] <;>
      simp only [first, second, Sum.elim_inl, h0, h1, h2] <;>
      norm_num [reattach, end₁, end₂] at *
    exact hu rfl
  | inr i =>
    fin_cases i <;> simp only [degreeWithin] <;>
      simp_rw [Finset.filter_insert, Finset.filter_singleton] <;>
      simp only [first, second, Sum.elim_inl, h0, h1, h2] <;>
      norm_num [reattach, end₁, end₂]

open scoped Classical in
/-- The expanded complete graph has a matching outside the cut-one face. -/
public theorem proper_cut_face :
    let end₁ : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
    let end₂ : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]
    ∃ labels : Labels end₁ end₂ 0, ∃ y,
    y ∈ labelledPerfectMatchingPolytope (first end₁ end₂ 0 labels) (second end₁ end₂ 0 labels) ∧
    (∑ e ∈ cut (first end₁ end₂ 0 labels) (second end₁ end₂ 0 labels) (tips 0), y e) = 3 ∧
    y ∉ cutOne end₁ end₂ 0 labels ∧ extend end₁ end₂ 0 labels (restrict y) ≠ y := by
  classical
  refine ⟨labels, ?_⟩
  let N : Finset (Fin 6 ⊕ Fin 3) := {Sum.inl 0, Sum.inl 1, Sum.inl 2}
  let y := labelledEdgeIndicator N
  have hcut : cut (first end₁ end₂ 0 labels) (second end₁ end₂ 0 labels) (tips 0) = N := by
    ext e
    cases e with
    | inl e =>
      rw [inl_mem_cut_tips_iff end₁ end₂ 0 labels loopless]
      fin_cases e <;> simp [N, end₁, end₂]
    | inr i => simp [N]
  have hmass : (∑ e ∈ cut (first end₁ end₂ 0 labels) (second end₁ end₂ 0 labels)
      (tips 0), y e) = 3 := by
    rw [hcut]
    simp [N, y]
    norm_num
  refine ⟨y, labelledEdgeIndicator_mem_labelledPerfectMatchingPolytope three_boundary_matching,
    hmass, ?_, ?_⟩
  · intro hy
    have h := (mem_cutOne_iff end₁ end₂ 0 labels y).mp hy
    rw [hmass] at h
    norm_num at h
  · intro hy
    have h := congrArg (fun z => z (Sum.inr 0)) hy
    change labelledEdgeIndicator N (Sum.inl 0) = labelledEdgeIndicator N (Sum.inr 0) at h
    have hl : labelledEdgeIndicator N (Sum.inl 0) = 1 :=
      labelledEdgeIndicator_apply_of_mem (by simp [N])
    have hr : labelledEdgeIndicator N (Sum.inr 0) = 0 :=
      labelledEdgeIndicator_apply_of_not_mem (by simp [N])
    rw [hl, hr] at h
    norm_num at h

end MathlibExtTest.GraphTheory.TriangleExpansionFace
