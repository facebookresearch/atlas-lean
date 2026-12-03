/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.TrapezoidalMap
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Set.Card

/-!
# Size of a trapezoidal map

Count the vertices by charging each one to a rectangle corner, an input endpoint, or the first
intersection of a ray from an endpoint in one of the two vertical directions. The launch point is
not a hit. Shared endpoints and repeated vertices count once. Count the faces separately by an
injective charge to the left rectangle side, a starting segment, or a distinct endpoint.

Source: David M. Mount, *CMSC 754: Computational Geometry*, Spring 2020, Lecture 8,
pp. 53–54 and Fig. 46:
<https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>.
-/

@[expose] public section

set_option autoImplicit false

open Set

namespace Cslib.Algorithms.Lean.Geometry.TrapezoidalMapInput

local notation "Plane" => ℝ × ℝ
local notation "seg[" s "]" => segment ℝ (s : Plane × Plane).1 s.2

variable (D : TrapezoidalMapInput)

/-- The finite set of input endpoints, identifying any coincident endpoints. -/
noncomputable def endpointFinset : Finset Plane := by
  classical
  exact (D.segments.image Prod.fst) ∪ (D.segments.image Prod.snd)

/-- The finite endpoint enumeration agrees with the endpoint set of the map. -/
theorem mem_endpointFinset {e : Plane} : e ∈ D.endpointFinset ↔ e ∈ D.endpoints := by
  classical
  simp only [endpointFinset, Finset.mem_union, Finset.mem_image, mem_endpoints_iff]
  constructor
  · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact ⟨s, hs, Or.inl rfl⟩
    · exact ⟨s, hs, Or.inr rfl⟩
  · rintro ⟨s, hs, rfl | rfl⟩
    · exact Or.inl ⟨s, hs, rfl⟩
    · exact Or.inr ⟨s, hs, rfl⟩

/-- A family of `n` segments has at most `2 * n` distinct endpoints. -/
theorem card_endpointFinset_le : D.endpointFinset.card ≤ 2 * D.segments.card := by
  classical
  unfold endpointFinset
  exact (Finset.card_union_le _ _).trans (by
    simpa only [two_mul] using Nat.add_le_add Finset.card_image_le Finset.card_image_le)

private theorem endpoint_inside {e : Plane} (he : e ∈ D.endpoints) :
    e ∈ Ioo D.lo.1 D.hi.1 ×ˢ Ioo D.lo.2 D.hi.2 := by
  obtain ⟨s, hs, rfl | rfl⟩ := D.mem_endpoints_iff.mp he
  · exact D.inside s hs (left_mem_segment _ _ _)
  · exact D.inside s hs (right_mem_segment _ _ _)

private theorem support_ordered {s : Plane × Plane} (hs : s ∈ D.supports) : s.1.1 < s.2.1 := by
  classical
  simp only [supports, Finset.mem_insert] at hs
  rcases hs with rfl | rfl | hs
  · exact D.width
  · exact D.width
  · exact D.ordered s hs

/-- Heights where the line at abscissa `x` meets the input segments or the horizontal sides of
 the rectangle. A segment contributes only if its closed horizontal interval contains `x`. -/
noncomputable def supportHeights (x : ℝ) : Finset ℝ := by
  classical
  exact (D.supports.filter fun s => x ∈ Icc s.1.1 s.2.1).image fun s => lineY s.1 s.2 x

/-- A height is in the finite slice exactly when its point lies on a support. -/
theorem mem_supportHeights {x y : ℝ} :
    y ∈ D.supportHeights x ↔ ∃ s ∈ D.supports, (x, y) ∈ seg[s] := by
  classical
  simp only [supportHeights, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨s, ⟨hs, hx⟩, rfl⟩
    exact ⟨s, hs, (mem_segment_iff_lineY (D.support_ordered hs)).mpr ⟨hx.1, hx.2, rfl⟩⟩
  · rintro ⟨s, hs, hp⟩
    obtain ⟨hl, hr, hy⟩ := (mem_segment_iff_lineY (D.support_ordered hs)).mp hp
    exact ⟨s, ⟨hs, hl, hr⟩, hy.symm⟩

private theorem bottom_mem {x : ℝ} (hx : x ∈ Icc D.lo.1 D.hi.1) :
    D.lo.2 ∈ D.supportHeights x := by
  classical
  refine (D.mem_supportHeights).mpr ⟨(D.lo, (D.hi.1, D.lo.2)), by simp [supports], ?_⟩
  exact (mem_segment_iff_lineY (q := (D.hi.1, D.lo.2)) (z := (x, D.lo.2)) D.width).mpr
    ⟨hx.1, hx.2, by simp [lineY]⟩

private theorem top_mem {x : ℝ} (hx : x ∈ Icc D.lo.1 D.hi.1) :
    D.hi.2 ∈ D.supportHeights x := by
  classical
  refine (D.mem_supportHeights).mpr ⟨((D.lo.1, D.hi.2), D.hi), by simp [supports], ?_⟩
  exact (mem_segment_iff_lineY (p := (D.lo.1, D.hi.2)) (z := (x, D.hi.2)) D.width).mpr
    ⟨hx.1, hx.2, by simp [lineY]⟩

/-- First support hit strictly above `e`, on the vertical line through `e`. If the ray misses
 all supports, the definition returns the point at the top height of the rectangle. For an input
 endpoint the filtered slice is nonempty, as it contains the top support. -/
noncomputable def hitAbove (e : Plane) : Plane := by
  classical
  let heights := (D.supportHeights e.1).filter (e.2 < ·)
  exact (e.1, if h : heights.Nonempty then heights.min' h else D.hi.2)

/-- First support hit strictly below `e`, on the vertical line through `e`. If the ray misses
 all supports, the definition returns the point at the bottom height of the rectangle. For an
 input endpoint the filtered slice is nonempty, as it contains the bottom support. -/
noncomputable def hitBelow (e : Plane) : Plane := by
  classical
  let heights := (D.supportHeights e.1).filter (· < e.2)
  exact (e.1, if h : heights.Nonempty then heights.max' h else D.lo.2)

private theorem above_nonempty {e : Plane} (he : e ∈ D.endpoints) :
    ((D.supportHeights e.1).filter (e.2 < ·)).Nonempty := by
  classical
  obtain ⟨hx, hy⟩ := D.endpoint_inside he
  exact ⟨D.hi.2, Finset.mem_filter.mpr ⟨D.top_mem ⟨hx.1.le, hx.2.le⟩, hy.2⟩⟩

private theorem below_nonempty {e : Plane} (he : e ∈ D.endpoints) :
    ((D.supportHeights e.1).filter (· < e.2)).Nonempty := by
  classical
  obtain ⟨hx, hy⟩ := D.endpoint_inside he
  exact ⟨D.lo.2, Finset.mem_filter.mpr ⟨D.bottom_mem ⟨hx.1.le, hx.2.le⟩, hy.1⟩⟩

/-- At an input endpoint, the upward hit has the same abscissa and is the least support height
 strictly greater than the endpoint height. In particular the launch itself cannot be a hit. -/
theorem hitAbove_spec {e : Plane} (he : e ∈ D.endpoints) :
    (D.hitAbove e).1 = e.1 ∧
      (D.hitAbove e).2 ∈ D.supportHeights e.1 ∧ e.2 < (D.hitAbove e).2 ∧
      ∀ y ∈ D.supportHeights e.1, e.2 < y → (D.hitAbove e).2 ≤ y := by
  classical
  have h := D.above_nonempty he
  have hm := Finset.mem_filter.mp (Finset.min'_mem _ h)
  simp only [hitAbove, dite_eq_left h]
  exact ⟨trivial, hm.1, hm.2, fun y hy hy' =>
    Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hy, hy'⟩)⟩

/-- At an input endpoint, the downward hit has the same abscissa and is the greatest support
 height strictly less than the endpoint height. -/
theorem hitBelow_spec {e : Plane} (he : e ∈ D.endpoints) :
    (D.hitBelow e).1 = e.1 ∧
      (D.hitBelow e).2 ∈ D.supportHeights e.1 ∧ (D.hitBelow e).2 < e.2 ∧
      ∀ y ∈ D.supportHeights e.1, y < e.2 → y ≤ (D.hitBelow e).2 := by
  classical
  have h := D.below_nonempty he
  have hm := Finset.mem_filter.mp (Finset.max'_mem _ h)
  simp only [hitBelow, dite_eq_left h]
  exact ⟨trivial, hm.1, hm.2, fun y hy hy' =>
    Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hy, hy'⟩)⟩

private theorem interior_height_mem_segment {x y : ℝ} (hm : y ∈ D.supportHeights x)
    (hy : y ∈ Ioo D.lo.2 D.hi.2) : ∃ s ∈ D.segments, (x, y) ∈ seg[s] := by
  classical
  obtain ⟨s, hs, hp⟩ := D.mem_supportHeights.mp hm
  simp only [supports, Finset.mem_insert] at hs
  rcases hs with rfl | rfl | hs
  · have he : y = D.lo.2 := by
      simpa [lineY] using
        ((mem_segment_iff_lineY (q := (D.hi.1, D.lo.2)) (z := (x, y)) D.width).mp hp).2.2
    exact (hy.1.ne he.symm).elim
  · have he : y = D.hi.2 := by
      simpa [lineY] using
        ((mem_segment_iff_lineY (p := (D.lo.1, D.hi.2)) (z := (x, y)) D.width).mp hp).2.2
    exact (hy.2.ne he).elim
  · exact ⟨s, hs, hp⟩

/-- On the vertical line through an input endpoint, the wall is exactly the closed interval
between its downward and upward first-hit heights. Both hits belong to the wall. -/
theorem mem_walls_at_endpoint_iff {e : Plane} (he : e ∈ D.endpoints) {y : ℝ} :
    (e.1, y) ∈ D.walls ↔ y ∈ Icc (D.hitBelow e).2 (D.hitAbove e).2 := by
  obtain ⟨hx, hy⟩ := D.endpoint_inside he
  have hx' := Ioo_subset_Icc_self hx
  obtain ⟨_, hmU, hU, hleast⟩ := D.hitAbove_spec he
  obtain ⟨_, hmL, hL, hgreatest⟩ := D.hitBelow_spec he
  have hlow := hgreatest D.lo.2 (D.bottom_mem hx') hy.1
  have hhigh := hleast D.hi.2 (D.top_mem hx') hy.2
  rw [D.mem_walls_iff]
  constructor
  · rintro ⟨hp, f, hf, hxf, hw⟩
    have hef := D.endpoint_inj he hf hxf
    subst f
    constructor
    · by_contra! h
      have hh : (D.hitBelow e).2 ∈ Ioo D.lo.2 D.hi.2 :=
        ⟨hp.2.1.trans_lt h, hL.trans hy.2⟩
      obtain ⟨s, hs, hmem⟩ := D.interior_height_mem_segment hmL hh
      rw [min_eq_left (h.trans hL).le, max_eq_right (h.trans hL).le] at hw
      exact hw ⟨s, hs, _, ⟨h, hL⟩, hmem⟩
    · by_contra! h
      have hh : (D.hitAbove e).2 ∈ Ioo D.lo.2 D.hi.2 :=
        ⟨hy.1.trans hU, h.trans_le hp.2.2⟩
      obtain ⟨s, hs, hmem⟩ := D.interior_height_mem_segment hmU hh
      rw [min_eq_right (hU.trans h).le, max_eq_left (hU.trans h).le] at hw
      exact hw ⟨s, hs, _, ⟨hU, h⟩, hmem⟩
  · rintro ⟨hl, hu⟩
    refine ⟨⟨hx', hlow.trans hl, hu.trans hhigh⟩, e, he, rfl, ?_⟩
    rintro ⟨s, hs, z, hz, hsz⟩
    have hm : z ∈ D.supportHeights e.1 :=
      D.mem_supportHeights.mpr ⟨s, by classical simp [supports, hs], hsz⟩
    rcases le_total y e.2 with h | h
    · rw [min_eq_left h, max_eq_right h] at hz
      exact (hl.trans_lt hz.1).not_ge (hgreatest z hm hz.2)
    · rw [min_eq_right h, max_eq_left h] at hz
      exact (hz.2.trans_le hu).not_ge (hleast z hm hz.1)

/-- The four corners of the bounding rectangle. -/
noncomputable def rectangleCorners : Finset Plane := by
  classical
  exact {D.lo, (D.lo.1, D.hi.2), (D.hi.1, D.lo.2), D.hi}

/-- The vertices of the trapezoidal map: rectangle corners, input endpoints and the first
 support hits of the two vertical rays from every distinct endpoint. The union counts any two
 coincident points only once. -/
noncomputable def mapVertices : Finset Plane := by
  classical
  exact ((D.rectangleCorners ∪ D.endpointFinset) ∪ D.endpointFinset.image D.hitAbove) ∪
    D.endpointFinset.image D.hitBelow

/-- A vertex is a corner, an input endpoint or a first hit in either direction. -/
theorem mem_mapVertices {p : Plane} : p ∈ D.mapVertices ↔
    p ∈ D.rectangleCorners ∨ p ∈ D.endpoints ∨
      (∃ e ∈ D.endpoints, p = D.hitAbove e ∨ p = D.hitBelow e) := by
  classical
  simp only [mapVertices, Finset.mem_union, Finset.mem_image, mem_endpointFinset]
  constructor
  · rintro (((hc | he) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩)
    · exact Or.inl hc
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr ⟨e, he, Or.inl rfl⟩)
    · exact Or.inr (Or.inr ⟨e, he, Or.inr rfl⟩)
  · rintro (hc | he | ⟨e, he, rfl | rfl⟩)
    · exact Or.inl (Or.inl (Or.inl hc))
    · exact Or.inl (Or.inl (Or.inr he))
    · exact Or.inl (Or.inr ⟨e, he, rfl⟩)
    · exact Or.inr ⟨e, he, rfl⟩

/-- **Vertex bound for a trapezoidal map.** The map of `n` nonvertical segments strictly
inside a rectangle has at most `6 * n + 4` distinct vertices. Segments meet only at shared
endpoints, and distinct endpoints have distinct abscissas. Each distinct endpoint contributes
itself and at most two vertical first hits, and the rectangle contributes its four corners.

Source: David M. Mount, *CMSC 754: Computational Geometry*, Spring 2020, Lecture 8, p. 54. -/
theorem card_mapVertices_le : D.mapVertices.card ≤ 6 * D.segments.card + 4 := by
  classical
  have hc : D.rectangleCorners.card ≤ 4 := by
    unfold rectangleCorners
    calc
      _ ≤ (insert (D.lo.1, D.hi.2) ({(D.hi.1, D.lo.2), D.hi} : Finset Plane)).card + 1 :=
        Finset.card_insert_le _ _
      _ ≤ ({(D.hi.1, D.lo.2), D.hi} : Finset Plane).card + 1 + 1 := by
        exact Nat.add_le_add_right (Finset.card_insert_le _ _) _
      _ ≤ 4 := by
        have h : ({(D.hi.1, D.lo.2), D.hi} : Finset Plane).card ≤ 2 := by
          simpa using Finset.card_insert_le (D.hi.1, D.lo.2) {D.hi}
        omega
  have h := D.card_endpointFinset_le
  have hu : (D.endpointFinset.image D.hitAbove).card ≤ D.endpointFinset.card := Finset.card_image_le
  have hl : (D.endpointFinset.image D.hitBelow).card ≤ D.endpointFinset.card := Finset.card_image_le
  have h₁ := Finset.card_union_le D.rectangleCorners D.endpointFinset
  have h₂ := Finset.card_union_le (D.rectangleCorners ∪ D.endpointFinset)
    (D.endpointFinset.image D.hitAbove)
  have h₃ := Finset.card_union_le
    ((D.rectangleCorners ∪ D.endpointFinset) ∪ D.endpointFinset.image D.hitAbove)
    (D.endpointFinset.image D.hitBelow)
  unfold mapVertices
  omega

section Faces

open scoped Topology

local notation "Seg" => Plane × Plane
local notation "Y[" s "]" => lineY (s : Seg).1 s.2
local notation "faces[" d "]" => Subtype.val (α := Set (Set Plane)) (trapezoidalMap d)

private structure FaceBounds (F : Set Plane) where
  bottom : Seg
  top : Seg
  left : ℝ
  right : ℝ
  bottom_mem : bottom ∈ D.supports
  top_mem : top ∈ D.supports
  interval : left < right
  bottom_span : Icc left right ⊆ Icc bottom.1.1 bottom.2.1
  order : ∀ x ∈ Icc left right, Y[bottom] x ≤ Y[top] x
  left_source : left = D.lo.1 ∨ ∃ e ∈ D.endpoints, e.1 = left ∧
    e.2 ∈ Icc (Y[bottom] left) (Y[top] left)
  positive : Y[bottom] left < Y[top] left ∨ Y[bottom] right < Y[top] right
  face_eq : F = {p | p.1 ∈ Ioo left right ∧ p.2 ∈ Ioo (Y[bottom] p.1) (Y[top] p.1)}

private noncomputable def bounds (F : faces[D]) : FaceBounds D F.val :=
  Classical.choice <| by
    obtain ⟨b, hb, t, ht, l, r, hlr, hbs, _hts, horder, hl, _hr, hpos, heq⟩ :=
      (trapezoidalMap D).property F.val F.property
    exact ⟨⟨b, t, l, r, hb, ht, hlr, hbs, horder, hl, hpos, heq⟩⟩

private theorem FaceBounds.gap_pos {F : Set Plane} (w : FaceBounds D F)
    {x : ℝ} (hx : x ∈ Ioo w.left w.right) : Y[w.bottom] x < Y[w.top] x := by
  let gap (a : ℝ) := Y[w.top] a - Y[w.bottom] a
  let slope (s : Seg) := (s.2.2 - s.1.2) / (s.2.1 - s.1.1)
  have hdiff (a b : ℝ) : gap a - gap b = (a - b) * (slope w.top - slope w.bottom) := by
    dsimp only [gap, slope]
    linear_combination lineY_sub w.top.1 w.top.2 a b - lineY_sub w.bottom.1 w.bottom.2 a b
  have hinterp : (w.right - w.left) * gap x =
      (w.right - x) * gap w.left + (x - w.left) * gap w.right := by
    linear_combination (w.right - w.left) * hdiff x w.left - (x - w.left) * hdiff w.right w.left
  have hl : 0 ≤ gap w.left := sub_nonneg.mpr (w.order _ ⟨le_rfl, w.interval.le⟩)
  have hr : 0 ≤ gap w.right := sub_nonneg.mpr (w.order _ ⟨w.interval.le, le_rfl⟩)
  have hpos : 0 < (w.right - w.left) * gap x := by
    rw [hinterp]
    rcases w.positive with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr h))
        (mul_nonneg (sub_nonneg.mpr hx.1.le) hr)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hx.2.le) hl)
        (mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr h))
  exact sub_pos.mp (pos_of_mul_pos_right hpos (sub_nonneg.mpr w.interval.le))

private theorem face_eq_of_common_point {F G : faces[D]} {p : Plane}
    (hF : p ∈ F.val) (hG : p ∈ G.val) : F = G := by
  obtain ⟨f, _, hf⟩ := mem_trapezoidalMap_iff.mp F.property
  obtain ⟨g, _, hg⟩ := mem_trapezoidalMap_iff.mp G.property
  rw [← hf] at hF
  rw [← hg] at hG
  apply Subtype.ext
  refine hf.symm.trans ((connectedComponentIn_eq hF).trans ?_)
  exact (connectedComponentIn_eq hG).symm.trans hg

private theorem face_eq_of_same_bottom {F G : faces[D]} (u : FaceBounds D F.val)
    (v : FaceBounds D G.val) (hl : u.left = v.left) (hb : u.bottom = v.bottom) : F = G := by
  let x := (u.left + min u.right v.right) / 2
  have hmin : u.left < min u.right v.right := lt_min u.interval (hl.trans_lt v.interval)
  have hx : x ∈ Ioo u.left (min u.right v.right) := by
    dsimp only [x]; exact ⟨by linarith, by linarith⟩
  have hxu : x ∈ Ioo u.left u.right := ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
  have hxv : x ∈ Ioo v.left v.right := ⟨hl.symm.trans_lt hx.1, hx.2.trans_le (min_le_right _ _)⟩
  have hu := u.gap_pos D hxu
  have hv := v.gap_pos D hxv
  rw [← hb] at hv
  have hlt : Y[u.bottom] x < min (Y[u.top] x) (Y[v.top] x) := lt_min hu hv
  let y := (Y[u.bottom] x + min (Y[u.top] x) (Y[v.top] x)) / 2
  have hyl : Y[u.bottom] x < y := by dsimp only [y]; linarith
  have hyr : y < min (Y[u.top] x) (Y[v.top] x) := by dsimp only [y]; linarith
  apply D.face_eq_of_common_point (p := (x, y))
  · rw [u.face_eq]; exact ⟨hxu, hyl, hyr.trans_le (min_le_left _ _)⟩
  · rw [v.face_eq]; exact ⟨hxv, hb ▸ hyl, hyr.trans_le (min_le_right _ _)⟩

private theorem height_continuous (s : Seg) : Continuous Y[s] := by
  unfold lineY
  fun_prop

private theorem exists_right_near {l r : ℝ} {P : ℝ → Prop} (h : l < r)
    (hp : ∀ᶠ x in 𝓝 l, P x) : ∃ x ∈ Ioo l r, P x := by
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.mp hp
  let d := min ε (r - l) / 2
  have hd : 0 < d := div_pos (lt_min hε (sub_pos.mpr h)) (by norm_num)
  have h₁ : d < ε := by
    dsimp only [d]
    linarith [min_le_left ε (r - l)]
  have h₂ : d < r - l := by
    dsimp only [d]
    linarith [min_le_right ε (r - l)]
  refine ⟨l + d, ⟨by linarith, by linarith⟩, hnear ?_⟩
  rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hd]
  exact h₁

private theorem face_eq_of_both_below {F G : faces[D]} (u : FaceBounds D F.val)
    (v : FaceBounds D G.val) (e : Plane) (hu : u.left = e.1) (hv : v.left = e.1)
    (hbu : Y[u.bottom] e.1 < e.2) (hbv : Y[v.bottom] e.1 < e.2)
    (htu : e.2 ≤ Y[u.top] e.1) (htv : e.2 ≤ Y[v.top] e.1) : F = G := by
  let y := (max (Y[u.bottom] e.1) (Y[v.bottom] e.1) + e.2) / 2
  have hmax : max (Y[u.bottom] e.1) (Y[v.bottom] e.1) < e.2 := max_lt hbu hbv
  have hlow : max (Y[u.bottom] e.1) (Y[v.bottom] e.1) < y := by dsimp only [y]; linarith
  have hup : y < e.2 := by dsimp only [y]; linarith
  have subu : ∀ᶠ x in 𝓝 e.1, Y[u.bottom] x < y := by
    exact (height_continuous u.bottom).continuousAt.eventually_lt continuousAt_const
      ((le_max_left _ _).trans_lt hlow)
  have subv : ∀ᶠ x in 𝓝 e.1, Y[v.bottom] x < y := by
    exact (height_continuous v.bottom).continuousAt.eventually_lt continuousAt_const
      ((le_max_right _ _).trans_lt hlow)
  have supu : ∀ᶠ x in 𝓝 e.1, y < Y[u.top] x :=
    continuousAt_const.eventually_lt (height_continuous u.top).continuousAt (hup.trans_le htu)
  have supv : ∀ᶠ x in 𝓝 e.1, y < Y[v.top] x :=
    continuousAt_const.eventually_lt (height_continuous v.top).continuousAt (hup.trans_le htv)
  have hright : e.1 < min u.right v.right :=
    lt_min (hu.symm.trans_lt u.interval) (hv.symm.trans_lt v.interval)
  obtain ⟨x, hx, ⟨hbu', htu'⟩, ⟨hbv', htv'⟩⟩ :=
    exists_right_near hright ((subu.and supu).and (subv.and supv))
  apply D.face_eq_of_common_point (p := (x, y))
  · rw [u.face_eq]; exact ⟨⟨hu.trans_lt hx.1, hx.2.trans_le (min_le_left _ _)⟩, hbu', htu'⟩
  · rw [v.face_eq]; exact ⟨⟨hv.trans_lt hx.1, hx.2.trans_le (min_le_right _ _)⟩, hbv', htv'⟩

private theorem bounds_bottom_at_left {F : faces[D]} (w : FaceBounds D F.val)
    (hl : w.left = D.lo.1) : w.bottom = (D.lo, (D.hi.1, D.lo.2)) := by
  classical
  have hw := w.bottom_mem
  simp only [supports, Finset.mem_insert] at hw
  rcases hw with h | h | h
  · exact h
  · exfalso
    let x := (w.left + w.right) / 2
    have hx : x ∈ Ioo w.left w.right := by
      have hlt := w.interval
      dsimp only [x]; exact ⟨by linarith, by linarith⟩
    have hg := w.gap_pos D hx
    let p : Plane := (x, (Y[w.bottom] x + Y[w.top] x) / 2)
    have hp : p ∈ F.val := by
      rw [w.face_eq]; exact ⟨hx, by dsimp only [p]; linarith, by dsimp only [p]; linarith⟩
    obtain ⟨z, _, hz⟩ := mem_trapezoidalMap_iff.mp F.property
    have hfree : p ∈ D.freeRegion := connectedComponentIn_subset _ _ (hz.symm ▸ hp)
    have hy : p.2 < D.hi.2 := hfree.1.2.2
    have hhi : Y[w.bottom] x = D.hi.2 := by simp [h, lineY]
    dsimp only [p] at hy
    linarith
  · exfalso
    have hspan := (w.bottom_span ⟨le_rfl, w.interval.le⟩).1
    have hinside := D.endpoint_inside (D.mem_endpoints_iff.mpr ⟨w.bottom, h, Or.inl rfl⟩)
    exact (hinside.1.1.trans_le (hl ▸ hspan)).false

private theorem lower_starts_or_below {F : faces[D]} (w : FaceBounds D F.val)
    {e : Plane} (he : e ∈ D.endpoints) (hl : w.left = e.1)
    (h : e.2 ∈ Icc (Y[w.bottom] w.left) (Y[w.top] w.left)) :
    (w.bottom ∈ D.segments ∧ w.bottom.1 = e) ∨ Y[w.bottom] e.1 < e.2 := by
  classical
  by_cases hlt : Y[w.bottom] e.1 < e.2
  · exact Or.inr hlt
  · left
    have hEq : e.2 = Y[w.bottom] e.1 := le_antisymm (not_lt.mp hlt) (hl ▸ h.1)
    have hbs := w.bottom_mem
    simp only [supports, Finset.mem_insert] at hbs
    obtain ⟨_, hy⟩ := D.endpoint_inside he
    rcases hbs with hbs | hbs | hbs
    · have hb : Y[w.bottom] e.1 = D.lo.2 := by simp [hbs, lineY]
      exact (hy.1.not_ge (hEq.trans hb).le).elim
    · have hb : Y[w.bottom] e.1 = D.hi.2 := by simp [hbs, lineY]
      exact (hy.2.ne (hEq.trans hb)).elim
    · refine ⟨hbs, ?_⟩
      have hspan := w.bottom_span ⟨le_rfl, w.interval.le⟩
      have hb : e ∈ seg[w.bottom] := (mem_segment_iff_lineY (D.ordered _ hbs)).mpr
        ⟨hl ▸ hspan.1, hl ▸ hspan.2, hEq⟩
      obtain ⟨s, hs, hse⟩ := D.mem_endpoints_iff.mp he
      have hbe : e = w.bottom.1 ∨ e = w.bottom.2 := by
        by_cases heq : w.bottom = s
        · simpa only [heq] using hse
        · have hsseg : e ∈ seg[s] := by
            rcases hse with rfl | rfl
            · exact left_mem_segment _ _ _
            · exact right_mem_segment _ _ _
          have hends := (D.meet hbs hs heq ⟨hb, hsseg⟩).1
          simpa only [mem_insert_iff, mem_singleton_iff] using hends
      rcases hbe with hr | hr
      · exact hr.symm
      · have hright := (w.bottom_span ⟨w.interval.le, le_rfl⟩).2
        have heq : w.left = w.bottom.2.1 := hl.trans (congrArg Prod.fst hr)
        exact (w.interval.not_ge (heq ▸ hright)).elim

private abbrev FaceCharge := Option ((↥D.segments) ⊕ (↥D.endpointFinset))

private def Charges {F : Set Plane} (w : FaceBounds D F) : FaceCharge D → Prop
  | none => w.left = D.lo.1
  | some (.inl s) => w.left = s.val.1.1 ∧ w.bottom = s.val
  | some (.inr e) => w.left = e.val.1 ∧ Y[w.bottom] e.val.1 < e.val.2 ∧ e.val.2 ≤ Y[w.top] e.val.1

private theorem exists_charge (F : faces[D]) : ∃ k, Charges D (D.bounds F) k := by
  let w := D.bounds F
  rcases w.left_source with hl | ⟨e, he, hl, hy⟩
  · exact ⟨none, hl⟩
  · rcases D.lower_starts_or_below w he hl.symm hy with ⟨hs, hstart⟩ | hbelow
    · exact ⟨some (.inl ⟨w.bottom, hs⟩), hl.symm.trans (congrArg Prod.fst hstart.symm), rfl⟩
    · exact ⟨some (.inr ⟨e, D.mem_endpointFinset.mpr he⟩), hl.symm, hbelow, hl.symm ▸ hy.2⟩

private theorem face_eq_of_same_charge {F G : faces[D]} {k : FaceCharge D}
    (u : Charges D (D.bounds F) k) (v : Charges D (D.bounds G) k) : F = G := by
  cases k with
  | none =>
    exact D.face_eq_of_same_bottom (D.bounds F) (D.bounds G) (u.trans v.symm)
      ((D.bounds_bottom_at_left (D.bounds F) u).trans (D.bounds_bottom_at_left (D.bounds G) v).symm)
  | some k =>
    cases k with
    | inl _ =>
      exact D.face_eq_of_same_bottom (D.bounds F) (D.bounds G)
        (u.1.trans v.1.symm) (u.2.trans v.2.symm)
    | inr e =>
      exact D.face_eq_of_both_below (D.bounds F) (D.bounds G) e.val
        u.1 v.1 u.2.1 v.2.1 u.2.2 v.2.2

/-- **Face bound for a trapezoidal map.** For `n` nonvertical segments strictly inside a
rectangle, meeting only at shared endpoints and with distinct abscissas for distinct endpoints,
the connected components of the free region form a finite set of at most `3 * n + 1` faces.
The free region is the open rectangle minus the segments and their vertical walls. An extra
charge is available at the left rectangle side, and each face starting at an input endpoint
is charged to either a segment starting there or the endpoint itself. The charge is injective.

Source: David M. Mount, *CMSC 754: Computational Geometry*, Spring 2020, Lecture 8, p. 54. -/
theorem ncard_trapezoidalMap_faces_le :
    faces[D].Finite ∧ faces[D].ncard ≤ 3 * D.segments.card + 1 := by
  classical
  let charge : faces[D] → FaceCharge D := fun F => Classical.choose (D.exists_charge F)
  have hcharge (F : faces[D]) : Charges D (D.bounds F) (charge F) :=
    Classical.choose_spec (D.exists_charge F)
  have hinj : Function.Injective charge := by
    intro F G h
    exact D.face_eq_of_same_charge (hcharge F) (h.symm ▸ hcharge G)
  let : Finite faces[D] := Finite.of_injective charge hinj
  let : Fintype faces[D] := Fintype.ofFinite faces[D]
  refine ⟨Set.finite_def.mpr ⟨inferInstance⟩, ?_⟩
  have hc := Fintype.card_le_of_injective charge hinj
  rw [Set.fintypeCard_eq_ncard, Fintype.card_option, Fintype.card_sum, Fintype.card_coe,
    Fintype.card_coe] at hc
  have he := D.card_endpointFinset_le
  omega

/-- **Size of a trapezoidal map.** For `n` closed nonvertical segments strictly inside a rectangle,
meeting only at shared endpoints and with distinct abscissas for distinct endpoints, the
trapezoidal map has at most `6 * n + 4` distinct vertices and at most `3 * n + 1` faces.
The vertices are the rectangle corners, distinct endpoints and vertical first hits; the faces
are the connected components after removing the segments and their walls from the open box.

Source: David M. Mount, *CMSC 754: Computational Geometry*, Spring 2020, Lecture 8, p. 54,
<https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>. -/
theorem trapezoidalMap_size : D.mapVertices.card ≤ 6 * D.segments.card + 4 ∧
    faces[D].Finite ∧ faces[D].ncard ≤ 3 * D.segments.card + 1 :=
  ⟨D.card_mapVertices_le, D.ncard_trapezoidalMap_faces_le⟩

end Faces

end Cslib.Algorithms.Lean.Geometry.TrapezoidalMapInput
