/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.AxisRectangle.Frame
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Geometric meaning of rectangle sides, interior and area

The endpoint tests correspond to the actual closed product in the real plane, and
for ordered sides its width times height is planar Lebesgue area. Endpoints may
coincide: a segment has no planar interior and contributes zero area.
-/

public section
namespace AxisRectangle
open Set MeasureTheory

/-- **The closed planar region of the four endpoints.** Both boundary edges and
corners belong to it when the rectangle is ordered.

Source: product of Mathlib closed intervals. -/
@[expose] def region (R : Frame ℝ) : Set (ℝ × ℝ) := Icc R.1.1 R.1.2 ×ˢ Icc R.2.1 R.2.2

/-- **Strict obstacle membership is exactly membership of the topological interior.**
This continues to hold when a side degenerates to zero length.

Source: Mathlib's `interior_prod_eq` and `interior_Icc` on the real line. -/
theorem interior_region (R : Frame ℝ) : interior (region R) = {p | Inside R p} := by
  rw [region,interior_prod_eq,interior_Icc,interior_Icc]; ext p; simp [Inside,and_assoc]

/-- **For two ordered rectangles the endpoint containment test is set inclusion.**
For the reverse implication the lower-left and upper-right corners of the inner box
recover the four coordinate inequalities.

Source: product interval geometry proved here. -/
theorem region_subset_iff {R S : Frame ℝ} (valid : Ordered R) :
    region R ⊆ region S ↔ Encloses S R := by
  constructor
  · intro sub
    have lo := sub (show (R.1.1,R.2.1) ∈ region R from ⟨⟨le_rfl,valid.1⟩,le_rfl,valid.2⟩)
    have hi := sub (show (R.1.2,R.2.2) ∈ region R from ⟨⟨valid.1,le_rfl⟩,valid.2,le_rfl⟩)
    exact ⟨lo.1.1,hi.1.2,lo.2.1,hi.2.2⟩
  · rintro ⟨l,r,b,t⟩ p ⟨⟨xl,xr⟩,yb,yt⟩
    exact ⟨⟨l.trans xl,xr.trans r⟩,b.trans yb,yt.trans t⟩

/-- **Planar Lebesgue area is the solver's width-times-height objective.** This uses
ordinary real measure of the closed rectangle in `ℝ × ℝ`, not a point count on a grid.

Source: Mathlib product volume and `Real.volume_real_Icc_of_le`. -/
theorem volume_region {R : Frame ℝ} (valid : Ordered R) : volume.real (region R) = area R := by
  rw [region,Measure.volume_eq_prod,measureReal_prod_prod,Real.volume_real_Icc_of_le valid.1,
    Real.volume_real_Icc_of_le valid.2]; rfl

end AxisRectangle
