/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The nearest-pair argument adapts the public distance characterization in
facebookresearch/atlas-lean, revision 0da6d25a2b49d9ab44b38e8c47cfe9a578707737,
CSLibExt/Algorithms/Lean/Geometry/VoronoiDiagram.lean.
Copyright (c) Meta Platforms, Inc. and affiliates. License: Apache License 2.0.
The source file does not list individual authors.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.VoronoiDiagram
public import Mathlib.Analysis.Convex.Topology

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Cells, edges and vertices of a planar Voronoi diagram

## Main results

* `Cslib.Algorithms.Lean.Geometry.voronoiDiagram_spec` proves the cell, edge and vertex
  specification for at least two distinct planar sites, without a general position assumption.

The private helpers `Cslib.Algorithms.Lean.Geometry.open_real_interval`,
`Cslib.Algorithms.Lean.Geometry.halfplane_frontier`,
`Cslib.Algorithms.Lean.Geometry.bisector_coordinate`, and
`Cslib.Algorithms.Lean.Geometry.classify_line_set` classify nonempty open convex subsets of ℝ,
identify half-plane frontiers and construct a bisector coordinate for two distinct points,
and transport intervals and their closures.
`Cslib.Algorithms.Lean.Geometry.edge_nearest_pair` connects the public distance and
nearest-site APIs.

## References

* D. M. Mount, *CMSC 754: Computational Geometry*, University of Maryland, Spring 2020,
  Lecture 11, pp. 67–69,
  https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf;
  F. Aurenhammer, "Voronoi diagrams — a survey of a fundamental geometric data structure",
  *ACM Computing Surveys* 23(3), 1991, p. 347.
-/

public section

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace
namespace Cslib.Algorithms.Lean.Geometry
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
private theorem open_real_interval (s : Set ℝ) (ho : IsOpen s) (hc : Convex ℝ s)
    (hne : s.Nonempty) :
    (∃ a b, a < b ∧ s = Ioo a b) ∨ (∃ a, s = Ioi a) ∨
      (∃ b, s = Iio b) ∨ s = univ := by
  have hlo (hb : BddBelow s) {x : ℝ} (hx : x ∈ s) : sInf s < x := by
    obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hx)
    obtain ⟨y, hly, hyx⟩ := exists_between hl
    exact (csInf_le hb (hsub ⟨hly, hyx.trans hu⟩)).trans_lt hyx
  have hhi (hb : BddAbove s) {x : ℝ} (hx : x ∈ s) : x < sSup s := by
    obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hx)
    obtain ⟨y, hxy, hyu⟩ := exists_between hu
    exact hxy.trans_le (le_csSup hb (hsub ⟨hl.trans hxy, hyu⟩))
  by_cases hb : BddBelow s <;> by_cases ha : BddAbove s
  · obtain ⟨x, hx⟩ := hne
    exact Or.inl ⟨sInf s, sSup s, (hlo hb hx).trans (hhi ha hx),
      Subset.antisymm (fun y hy => ⟨hlo hb hy, hhi ha hy⟩)
        ((show IsConnected s from ⟨⟨x, hx⟩, hc.isPreconnected⟩).Ioo_csInf_csSup_subset hb ha)⟩
  · exact Or.inr (Or.inl ⟨sInf s, Subset.antisymm (fun y hy => hlo hb hy)
      (hc.isPreconnected.Ioi_csInf_subset hb ha)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨sSup s, Subset.antisymm (fun y hy => hhi ha hy)
      (hc.isPreconnected.Iio_csSup_subset hb ha)⟩))
  · exact Or.inr (Or.inr (Or.inr (hc.isPreconnected.eq_univ_of_unbounded hb ha)))
private theorem halfplane_frontier (a b : Plane) (hab : a ≠ b) :
    frontier {q : Plane | ⟪b - a, q⟫ ≤ (‖b‖ ^ 2 - ‖a‖ ^ 2) / 2} =
      (AffineSubspace.perpBisector a b : Set Plane) := by
  let f := innerSL ℝ (b - a)
  have hv : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hf : Function.Surjective f := by
    intro r
    refine ⟨(r / ⟪b - a, b - a⟫) • (b - a), ?_⟩
    change ⟪b - a, (r / ⟪b - a, b - a⟫) • (b - a)⟫ = r
    rw [real_inner_smul_right, div_mul_cancel₀ _ (inner_self_ne_zero.mpr hv)]
  change frontier (f ⁻¹' Iic ((‖b‖ ^ 2 - ‖a‖ ^ 2) / 2)) = _
  rw [f.frontier_preimage hf, frontier_Iic]
  ext q
  simp only [mem_preimage, mem_singleton_iff, f, innerSL_apply_apply,
    SetLike.mem_coe, AffineSubspace.mem_perpBisector_iff_inner_eq_zero']
  have hm : ⟪b - a, midpoint ℝ a b⟫ = (‖b‖ ^ 2 - ‖a‖ ^ 2) / 2 := by
    rw [midpoint_eq_smul_add, inner_smul_right, inner_add_right, inner_sub_left,
      inner_sub_left, real_inner_comm b a, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    simp only [invOf_eq_inv]
    ring
  change ⟪b - a, q⟫ = _ ↔ ⟪b - a, q - midpoint ℝ a b⟫ = 0
  rw [inner_sub_right, hm, sub_eq_zero]
private theorem bisector_coordinate (a b : Plane) (hab : a ≠ b) :
    Nonempty (ℝ ≃ᴬ[ℝ] AffineSubspace.perpBisector a b) := by
  let S := AffineSubspace.perpBisector a b
  let : Fact (Module.finrank ℝ Plane = 1 + 1) := ⟨by simp⟩
  have hd : Module.finrank ℝ S.direction = 1 := by
    rw [AffineSubspace.direction_perpBisector]
    exact Submodule.finrank_orthogonal_span_singleton (n := 1) (sub_ne_zero.mpr hab.symm)
  obtain ⟨l⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one hd
  let p : S := ⟨midpoint ℝ a b, AffineSubspace.midpoint_mem_perpBisector a b⟩
  exact ⟨(l.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ p)).toContinuousAffineEquiv⟩
private theorem classify_line_set (E : Set Plane) (f : ℝ →ᵃ[ℝ] Plane)
    (hf : Topology.IsClosedEmbedding f) (ho : IsOpen (f ⁻¹' E)) (hc : Convex ℝ E)
    (hcover : E ⊆ range f) (hne : E.Nonempty) :
    (∃ a b : Plane, a ≠ b ∧
        E = openSegment ℝ a b ∧
        closure E = segment ℝ a b ∧
        closure E \ E = {a, b}) ∨
      (∃ a v : Plane, v ≠ 0 ∧
        E = (fun t : ℝ => a + t • v) '' Ioi 0 ∧
        closure E = (fun t : ℝ => a + t • v) '' Ici 0 ∧
        closure E \ E = {a}) ∨
      (∃ a v : Plane, v ≠ 0 ∧
        E = range (fun t : ℝ => a + t • v) ∧
        closure E = range (fun t : ℝ => a + t • v) ∧
        closure E \ E = ∅) := by
  let s := f ⁻¹' E
  have hinj := hf.isEmbedding.injective
  have he : f '' s = E := image_preimage_eq_of_subset hcover
  have hs : s.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨t, rfl⟩ := hcover hx
    exact ⟨t, hx⟩
  have hc' : Convex ℝ s := hc.affine_preimage f
  have hcl : closure E = f '' closure s := by rw [← he, hf.closure_image_eq]
  have hshift (a t : ℝ) : f (a + t) = f a + t • f.linear 1 := by
    have h : f (t + a) = f.linear t + f a := f.map_vadd a t
    have ht : f.linear t = t • f.linear 1 := by simpa using f.linear.map_smul t (1 : ℝ)
    simpa only [ht, add_comm] using h
  have hneg (a t : ℝ) : f (a - t) = f a + t • (-f.linear 1) := by
    simpa only [sub_eq_add_neg, neg_smul, smul_neg] using hshift a (-t)
  have hv : f.linear 1 ≠ 0 := by
    intro h
    have hh : f 1 = f 0 := by simpa [h] using hshift 0 1
    exact one_ne_zero (hinj hh)
  have hray (a : ℝ) : f '' Ioi a = (fun t : ℝ => f a + t • f.linear 1) '' Ioi 0 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t - a, (by simpa only [mem_Ioi] using sub_pos.mpr (mem_Ioi.mp ht)), ?_⟩
      dsimp only
      rw [← hshift]
      congr 1
      ring
    · rintro ⟨t, ht, rfl⟩
      exact ⟨a + t, by have ht := mem_Ioi.mp ht; apply mem_Ioi.mpr; linarith, hshift a t⟩
  have hcray (a : ℝ) : f '' Ici a = (fun t : ℝ => f a + t • f.linear 1) '' Ici 0 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t - a, (by simpa only [mem_Ici] using sub_nonneg.mpr (mem_Ici.mp ht)), ?_⟩
      dsimp only
      rw [← hshift]
      congr 1
      ring
    · rintro ⟨t, ht, rfl⟩
      exact ⟨a + t, by have ht := mem_Ici.mp ht; apply mem_Ici.mpr; linarith, hshift a t⟩
  have hlray (a : ℝ) : f '' Iio a = (fun t : ℝ => f a + t • (-f.linear 1)) '' Ioi 0 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨a - t, (by simpa only [mem_Ioi] using sub_pos.mpr (mem_Iio.mp ht)), ?_⟩
      dsimp only
      rw [← hneg]
      congr 1
      ring
    · rintro ⟨t, ht, rfl⟩
      exact ⟨a - t, by have ht := mem_Ioi.mp ht; apply mem_Iio.mpr; linarith, hneg a t⟩
  have hclray (a : ℝ) : f '' Iic a = (fun t : ℝ => f a + t • (-f.linear 1)) '' Ici 0 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨a - t, (by simpa only [mem_Ici] using sub_nonneg.mpr (mem_Iic.mp ht)), ?_⟩
      dsimp only
      rw [← hneg]
      congr 1
      ring
    · rintro ⟨t, ht, rfl⟩
      exact ⟨a - t, by have ht := mem_Ici.mp ht; apply mem_Iic.mpr; linarith, hneg a t⟩
  rcases open_real_interval s ho hc' hs with ⟨a, b, hab, hs⟩ | ⟨a, hs⟩ | ⟨a, hs⟩ | hs
  · have he' : E = f '' Ioo a b := by rw [← he, hs]
    have hcl' : closure E = f '' Icc a b := by rw [hcl, hs, closure_Ioo hab.ne]
    refine Or.inl ⟨f a, f b, hinj.ne hab.ne, ?_, ?_, ?_⟩
    · rw [he', ← openSegment_eq_Ioo hab, image_openSegment]
    · rw [hcl', ← segment_eq_Icc hab.le, image_segment]
    · rw [hcl', he', ← image_sdiff hinj, Icc_sdiff_Ioo_same hab.le, image_pair]
  · have he' : E = f '' Ioi a := by rw [← he, hs]
    have hcl' : closure E = f '' Ici a := by rw [hcl, hs, closure_Ioi]
    refine Or.inr (Or.inl ⟨f a, f.linear 1, hv, he'.trans (hray a),
      hcl'.trans (hcray a), ?_⟩)
    rw [hcl', he', ← image_sdiff hinj, Ici_sdiff_Ioi_same, image_singleton]
  · have he' : E = f '' Iio a := by rw [← he, hs]
    have hcl' : closure E = f '' Iic a := by rw [hcl, hs, closure_Iio]
    refine Or.inr (Or.inl ⟨f a, -f.linear 1, neg_ne_zero.mpr hv, he'.trans (hlray a),
      hcl'.trans (hclray a), ?_⟩)
    rw [hcl', he', ← image_sdiff hinj, Iic_sdiff_Iio_same, image_singleton]
  · have he' : E = range f := by rw [← he, hs, image_univ]
    have hcl' : closure E = range f := by rw [hcl, hs, closure_univ, image_univ]
    have hfun : (fun t : ℝ => f 0 + t • f.linear 1) = f := by
      funext t
      simpa only [zero_add] using (hshift 0 t).symm
    exact Or.inr (Or.inr ⟨f 0, f.linear 1, hv, by rwa [hfun], by rwa [hfun],
      by rw [hcl', he', Set.sdiff_self]⟩)

private theorem edge_nearest_pair (n : ℕ) (sites : Fin n ↪ Plane) (hn : 2 ≤ n)
    (i j : Fin n) (q : Plane) : q ∈ voronoiEdge sites hn i j ↔
      i ≠ j ∧ voronoiNearestSites sites hn q = {i, j} := by
  rw [mem_voronoiEdge_iff]
  constructor
  · rintro ⟨hij, heq, hlt⟩
    have hi : ∀ k, dist q (sites i) ≤ dist q (sites k) := by
      intro k
      by_cases hki : k = i
      · simp only [hki, le_refl]
      by_cases hkj : k = j
      · simp only [hkj, heq, le_refl]
      exact (hlt k hki hkj).le
    refine ⟨hij, Finset.ext fun k => ?_⟩
    rw [mem_voronoiNearestSites_iff, mem_voronoiDiagram_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hk
      by_contra! h
      exact (hlt k h.1 h.2).not_ge (hk i)
    · rintro (rfl | rfl)
      · exact hi
      · simpa only [← heq] using hi
  · rintro ⟨hij, hp⟩
    have hi : ∀ k, dist q (sites i) ≤ dist q (sites k) :=
      mem_voronoiDiagram_iff.mp ((mem_voronoiNearestSites_iff (hn := hn)).mp (by simp [hp]))
    have hj : ∀ k, dist q (sites j) ≤ dist q (sites k) :=
      mem_voronoiDiagram_iff.mp ((mem_voronoiNearestSites_iff (hn := hn)).mp (by simp [hp]))
    refine ⟨hij, le_antisymm (hi j) (hj i), fun k hki hkj => (hi k).lt_of_ne ?_⟩
    intro heq
    have hk : k ∈ voronoiNearestSites sites hn q :=
      (mem_voronoiNearestSites_iff (hn := hn)).mpr
        (mem_voronoiDiagram_iff.mpr (fun l => heq ▸ hi l))
    rw [hp] at hk
    exact (Finset.mem_insert.mp hk).elim hki (fun h => hkj (Finset.mem_singleton.mp h))

/-- **Cells, edges and vertices of a planar Voronoi diagram, as a statement.**
For `n ≥ 2` distinct sites, the closed cells
are the finite intersections of the other sites' closed bisector half-planes, giving convex
polygonal regions that may be unbounded. There are `n` distinct cells and they cover the plane;
all distance minimizers are retained at ties. Vertices have at least three nearest sites.
The nonempty pair-edges are exactly the connected components of the two-nearest-site locus,
open relative to their perpendicular bisectors. Each is a nondegenerate open segment, an open
ray, or a line; its closure adds precisely its finite endpoints, all of which are vertices.
The embedding expresses distinctness, and no general position assumption is imposed.

Sources: D. M. Mount, *CMSC 754: Computational Geometry*, University of Maryland, Spring 2020,
Lecture 11, pp. 67–69,
https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf;
F. Aurenhammer, "Voronoi diagrams — a survey of a fundamental geometric data structure",
*ACM Computing Surveys* 23(3), 1991, p. 347. The cells here are closed; Mount starts with
strict cells and takes closures for the diagram. Polygonality is expressed by the finite
half-plane intersection, without a boundedness requirement. -/
public theorem voronoiDiagram_spec (n : ℕ) (sites : Fin n ↪ Plane) (hn : 2 ≤ n) :
    (∀ (i : Fin n) (q : Plane), q ∈ voronoiDiagram sites hn i ↔
      ∀ j : Fin n, ‖q - sites i‖ ≤ ‖q - sites j‖) ∧
    (∀ i : Fin n, voronoiDiagram sites hn i =
      ⋂ (j : Fin n) (_ : j ≠ i),
        {q : Plane | ⟪sites j - sites i, q⟫ ≤ (‖sites j‖ ^ 2 - ‖sites i‖ ^ 2) / 2}) ∧
    (∀ i j : Fin n, i ≠ j →
      frontier {q : Plane | ⟪sites j - sites i, q⟫ ≤
        (‖sites j‖ ^ 2 - ‖sites i‖ ^ 2) / 2} =
          (AffineSubspace.perpBisector (sites i) (sites j) : Set Plane)) ∧
    (∀ i : Fin n, IsClosed (voronoiDiagram sites hn i) ∧
      Convex ℝ (voronoiDiagram sites hn i) ∧ sites i ∈ voronoiDiagram sites hn i) ∧
    Function.Injective (voronoiDiagram sites hn) ∧
    (⋃ i : Fin n, voronoiDiagram sites hn i) = univ ∧
    (∀ (q : Plane) (i : Fin n), i ∈ voronoiNearestSites sites hn q ↔
      ∀ j : Fin n, dist q (sites i) ≤ dist q (sites j)) ∧
    (∀ q : Plane, q ∈ voronoiVertices sites hn ↔
      3 ≤ (voronoiNearestSites sites hn q).card) ∧
    (∀ (i j : Fin n) (q : Plane), q ∈ voronoiEdge sites hn i j ↔
      i ≠ j ∧ voronoiNearestSites sites hn q = {i, j}) ∧
    (∀ E : Set Plane,
      (∃ i j : Fin n, E = voronoiEdge sites hn i j ∧ E.Nonempty) ↔
        ∃ q : Plane, (voronoiNearestSites sites hn q).card = 2 ∧
          E = connectedComponentIn {x : Plane |
            (voronoiNearestSites sites hn x).card = 2} q) ∧
    (∀ i j : Fin n, i ≠ j →
      IsOpen ((↑) ⁻¹' voronoiEdge sites hn i j :
        Set (AffineSubspace.perpBisector (sites i) (sites j)))) ∧
    (∀ i j : Fin n,
      voronoiClosedEdge sites hn i j = closure (voronoiEdge sites hn i j) ∧
      voronoiClosedEdge sites hn i j \ voronoiEdge sites hn i j ⊆
        voronoiVertices sites hn) ∧
    (∀ i j : Fin n, (voronoiEdge sites hn i j).Nonempty →
      (∃ a b : Plane, a ≠ b ∧
        voronoiEdge sites hn i j = openSegment ℝ a b ∧
        voronoiClosedEdge sites hn i j = segment ℝ a b ∧
        voronoiClosedEdge sites hn i j \ voronoiEdge sites hn i j = {a, b}) ∨
      (∃ a v : Plane, v ≠ 0 ∧
        voronoiEdge sites hn i j = (fun t : ℝ => a + t • v) '' Ioi 0 ∧
        voronoiClosedEdge sites hn i j = (fun t : ℝ => a + t • v) '' Ici 0 ∧
        voronoiClosedEdge sites hn i j \ voronoiEdge sites hn i j = {a}) ∨
      (∃ a v : Plane, v ≠ 0 ∧
        voronoiEdge sites hn i j = range (fun t : ℝ => a + t • v) ∧
        voronoiClosedEdge sites hn i j = range (fun t : ℝ => a + t • v) ∧
        voronoiClosedEdge sites hn i j \ voronoiEdge sites hn i j = ∅))
    := by
  have hs (i : Fin n) : sites i ∈ voronoiDiagram sites hn i := by
    rw [mem_voronoiDiagram_iff]
    intro j
    simp only [dist_self]
    exact dist_nonneg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i q
    simpa only [dist_eq_norm] using
      (mem_voronoiDiagram_iff (sites := sites) (hn := hn) (i := i) (q := q))
  · intro i
    exact voronoiDiagram_eq_iInter
  · intro i j hij
    exact halfplane_frontier (sites i) (sites j) (sites.injective.ne hij)
  · intro i
    exact ⟨isClosed_voronoiDiagram, convex_voronoiDiagram, hs i⟩
  · intro i j hij
    have hi : sites i ∈ voronoiDiagram sites hn j := hij ▸ hs i
    apply sites.injective
    exact dist_eq_zero.mp (le_antisymm
      (by simpa only [dist_self] using (mem_voronoiDiagram_iff.mp hi) i) dist_nonneg)
  · exact iUnion_voronoiDiagram
  · intro q i
    exact mem_voronoiNearestSites_iff.trans mem_voronoiDiagram_iff
  · intro q
    change q ∈ voronoiVertices sites hn ↔ 2 < (voronoiNearestSites sites hn q).card
    rw [mem_voronoiVertices_iff, Finset.two_lt_card_iff]
    simp only [mem_voronoiNearestSites_iff]
  · intro i j q
    exact edge_nearest_pair n sites hn i j q
  · intro E
    constructor
    · rintro ⟨i, j, rfl, q, hq⟩
      have hp : i ≠ j ∧ voronoiNearestSites sites hn q = {i, j} := by
        exact (edge_nearest_pair n sites hn i j q).mp hq
      refine ⟨q, ?_, (connectedComponentIn_voronoiNearestSites_card_eq_two hq).symm⟩
      rw [hp.2, Finset.card_pair hp.1]
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨i, j, hij, hp⟩ := Finset.card_eq_two.mp hq
      have he : q ∈ voronoiEdge sites hn i j := by
        exact (edge_nearest_pair n sites hn i j q).mpr ⟨hij, hp⟩
      exact ⟨i, j, connectedComponentIn_voronoiNearestSites_card_eq_two he,
        q, mem_connectedComponentIn hq⟩
  · intro i j hij
    exact isOpen_voronoiEdge_preimage_perpBisector hij
  · intro i j
    exact ⟨voronoiClosedEdge_eq_closure, voronoiClosedEdge_sdiff_subset_vertices⟩
  · intro i j he
    obtain ⟨q, hq⟩ := he
    have hij := (mem_voronoiEdge_iff.mp hq).1
    let S := AffineSubspace.perpBisector (sites i) (sites j)
    obtain ⟨e⟩ := bisector_coordinate (sites i) (sites j) (sites.injective.ne hij)
    let f : ℝ →ᴬ[ℝ] Plane := S.subtypeA.comp e.toContinuousAffineMap
    have hf : Topology.IsClosedEmbedding f :=
      (Topology.IsClosedEmbedding.subtypeVal S.isClosed_of_finiteDimensional).comp
        e.toHomeomorph.isClosedEmbedding
    have ho : IsOpen (f ⁻¹' voronoiEdge sites hn i j) :=
      (isOpen_voronoiEdge_preimage_perpBisector hij).preimage e.continuous
    have hcover : voronoiEdge sites hn i j ⊆ range f := by
      intro x hx
      have hxs : x ∈ S :=
        AffineSubspace.mem_perpBisector_iff_dist_eq.mpr (mem_voronoiEdge_iff.mp hx).2.1
      refine ⟨e.symm ⟨x, hxs⟩, ?_⟩
      change (e (e.symm ⟨x, hxs⟩) : Plane) = x
      simp only [e.apply_symm_apply]
    simpa only [voronoiClosedEdge_eq_closure] using
      classify_line_set _ f.toAffineMap hf ho convex_voronoiEdge hcover ⟨q, hq⟩

end Cslib.Algorithms.Lean.Geometry
