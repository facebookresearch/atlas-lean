/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Connected.PolygonalDetours.Length
public import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Tactic

/-!
# The infimum and attainment of admissible polygonal lengths
-/

public noncomputable section
open Set Metric Module
namespace Topology.PolygonalDetours

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Two-segment path lengths.** The set of lengths $d(x,z)+d(z,y)$ over bends $z$ for which the
path along the segments $[x,z]$ and $[z,y]$ stays in $\Omega$. -/
@[expose]
def costs (Ω : Set E) (x y : E) : Set ℝ :=
  {l | ∃ z : E, range ((Path.segment x z).trans (Path.segment z y)) ⊆ Ω ∧ dist x z + dist z y = l}

/-- **The infimum of two-segment lengths after deleting the flats is the ordinary distance.**
For two surviving points of an open convex domain in a finite-dimensional real normed space,
remove countably many affine flats of codimension at least two. The greatest lower bound of
the sums of the segment lengths of all two-segment paths within the remainder is the ambient
distance between the endpoints.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §14, Problems 14.24x–14.25x, printed
p. 80. -/
theorem cost_glb [FiniteDimensional ℝ E] [Countable ι] (F : ι → AffineSubspace ℝ E)
    (gap : ∀ i, finrank ℝ (F i).direction + 2 ≤ finrank ℝ E) {Ω : Set E} (op : IsOpen Ω)
    (cv : Convex ℝ Ω) {x y : E} (hx : x ∈ Ω \ ⋃ i, (F i : Set E))
    (hy : y ∈ Ω \ ⋃ i, (F i : Set E)) : IsGLB (costs (Ω \ ⋃ i, (F i : Set E)) x y) (dist x y) := by
  constructor
  · rintro _ ⟨z, _, rfl⟩; exact dist_triangle x z y
  · intro b lower; by_contra! below
    obtain ⟨z, _, _, len, safe⟩ := short_detour F (P := ∅) countable_empty gap (by simp) op cv hx hy
      (sub_pos.mpr below)
    have ge := lower (show dist x z + dist z y ∈ costs (Ω \ ⋃ i, (F i : Set E)) x y from
      ⟨z, safe, rfl⟩); linarith

private lemma split_range {x z y : E} (h : z ∈ segment ℝ x y) :
    range ((Path.segment x z).trans (Path.segment z y)) = segment ℝ x y := by
  rw [segment_eq_image_lineMap] at h; obtain ⟨t, ht, rfl⟩ := h
  let f := AffineMap.lineMap (k := ℝ) x y
  have a := image_segment ℝ f 0 t; have b := image_segment ℝ f t 1
  rw [segment_eq_Icc ht.1] at a; rw [segment_eq_Icc ht.2] at b
  rw [Path.trans_range, Path.range_segment, Path.range_segment]
  simp only [f, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at a b
  rw [← a, ← b, ← image_union, Icc_union_Icc_eq_Icc ht.1 ht.2, segment_eq_image_lineMap]

/-- **In a strictly convex norm, exact shortest length requires an unobstructed straight segment.**
For any subset of a real strictly convex normed space, the ordinary distance between two points
is realized as the length of a two-segment path staying in the subset if and only if the full
straight segment between the two points lies in the subset.

Source: Derived here for the detours in connection with O. Viro, O. Ivanov, N. Netsvetaev and
V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §14, Problems 14.24x–14.25x, printed
p. 80. -/
theorem attained_iff [StrictConvexSpace ℝ E] (Ω : Set E) (x y : E) :
    dist x y ∈ costs Ω x y ↔ segment ℝ x y ⊆ Ω := by
  constructor
  · rintro ⟨z, safe, eq⟩
    rwa [split_range (dist_add_dist_eq_iff.mp eq).mem_segment] at safe
  · intro h; exact ⟨x, split_range (left_mem_segment ℝ x y) ▸ h, by simp⟩

end Topology.PolygonalDetours
