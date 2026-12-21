/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.AxisRectangle.Frame
public import MathlibExt.Order.Interval.OutwardGrid

/-!
# Feasible rectangles from vertical strips

Choose two possible vertical sides and collect only heights of obstacles strictly
between them. Every gap between consecutive active heights gives an interior-empty
rectangle. Obstacles on the proposed vertical sides are not active. Clipping the
coordinates to the outer box allows points outside it and repeated coordinate values.
-/

@[expose] public section
namespace Cslib.Algorithms.Lean.EmptyRectangle
open Finset AxisRectangle

/-- **Admissible vertical-side coordinates.** Besides the two walls, use abscissas
of supplied points falling in the horizontal extent of the box. Points outside the
vertical extent may contribute extra coordinates but never a false obstruction.

Source: coordinate-strip enumeration developed here for the planar problem of T. M. Chan,
*Faster Algorithms for Largest Empty Rectangles and Boxes*, arXiv:2103.08043v1 (2021), §1,
p. 1. -/
def columns (B : Frame ℚ) (P : Finset (ℚ × ℚ)) : Finset ℚ :=
  {B.1.1,B.1.2} ∪ (P.image Prod.fst).filter (fun u => B.1.1 ≤ u ∧ u ≤ B.1.2)

/-- **Active heights in an open vertical strip.** Include both horizontal walls and
the ordinates inside the closed vertical extent of points strictly between the chosen
abscissas. Equal ordinates collapse; a point on a chosen side is allowed.

Source: active-height construction proved correct here. -/
def levels (B : Frame ℚ) (P : Finset (ℚ × ℚ)) (l r : ℚ) : Finset ℚ :=
  {B.2.1,B.2.2} ∪ ((P.filter (fun p => l < p.1 ∧ p.1 < r)).image Prod.snd).filter
    (fun v => B.2.1 ≤ v ∧ v ≤ B.2.2)

/-- **Exactly which heights subdivide a strip.** A height is a horizontal box side or
is within the closed vertical extent and comes from a point strictly between the proposed
vertical sides. An exterior ordinate does not subdivide the strip.

Source: membership characterization of the strip construction here. -/
theorem mem_levels {B P l r v} : v ∈ levels B P l r ↔
    v = B.2.1 ∨ v = B.2.2 ∨ (B.2.1 ≤ v ∧ v ≤ B.2.2) ∧
      ∃ p ∈ P, l < p.1 ∧ p.1 < r ∧ p.2 = v := by
  simp [levels]; grind

private theorem col_bounds {B : Frame ℚ} {P} (valid : Ordered B) {u} (m : u ∈ columns B P) :
    B.1.1 ≤ u ∧ u ≤ B.1.2 := by simp [columns] at m; grind [Ordered]

private theorem row_bounds {B : Frame ℚ} {P l r v} (valid : Ordered B) (m : v ∈ levels B P l r) :
    B.2.1 ≤ v ∧ v ≤ B.2.2 := by rw [mem_levels] at m; grind [Ordered]

/-- **Candidate side tuples from a scan of consecutive active heights.** The function uses
`l,r` as supplied and does not check them. An ordered box and two increasing event columns
make these positive feasible rectangles, as in `strip_sound`.

Source: consecutive-gap construction here. -/
def strip (B : Frame ℚ) (P : Finset (ℚ × ℚ)) (l r : ℚ) : List (Frame ℚ) :=
  ((levels B P l r).consecutiveGaps).map (fun g => ((l,r),g))

/-- **Enumerated rectangles really are empty in the real plane.** A point strictly
inside would itself contribute an active level strictly between consecutive levels.

Source: strip soundness proved here. -/
theorem strip_sound {B P l r} (valid : Ordered B) (ml : l ∈ columns B P) (mr : r ∈ columns B P)
    (lt : l < r) {R} (m : R ∈ strip B P l r) : Feasible B P (lift R) := by
  obtain ⟨⟨b,t⟩,gap,rfl⟩ := List.mem_map.mp m
  obtain ⟨mb,mt,bt,clear⟩ := mem_consecutiveGaps.mp gap
  have hl := col_bounds valid ml; have hr := col_bounds valid mr
  have hb := row_bounds valid mb; have ht := row_bounds valid mt
  simp only [Feasible,lift,Ordered,Encloses,Inside,Rat.cast_le,Rat.cast_lt]
  refine ⟨⟨lt.le,bt.le⟩,⟨hl.1,hr.2,hb.1,ht.2⟩,?_⟩
  intro p hp h
  have y : p.2 ∈ levels B P l r := mem_levels.mpr (Or.inr (Or.inr
    ⟨⟨hb.1.trans h.2.2.1.le,h.2.2.2.le.trans ht.2⟩,p,hp,h.1,h.2.1,rfl⟩))
  exact clear _ y h.2.2.1 h.2.2.2

/-- **Each strip enumerates one fewer rectangles than distinct active heights.** This
is an output-size identity, not a claim that sorting or set operations take unit time.

Source: length of the consecutive-level enumeration proved here. -/
theorem strip_length (B P l r) : (strip B P l r).length = (levels B P l r).card - 1 := by
  simp [strip,length_consecutiveGaps]

end Cslib.Algorithms.Lean.EmptyRectangle
