/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Tactic.Linarith

/-!
# Where a convex function attains its maximum

The maximum level set is extreme, though not generally convex. Applying the Krein–Milman
lemma to that level set gives the continuous case of Bauer's maximum principle. The boundary
conclusion is intrinsic, so it applies even when the whole feasible set lies in a hyperplane.
-/

@[expose] public section

open Set

namespace ConvexOn

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E} {f : E → ℝ}

private theorem maximumLevel_isExtreme (hf : ConvexOn ℝ s f) {x : E} (hm : IsMaxOn f s x) :
    IsExtreme ℝ s (s ∩ f ⁻¹' {f x}) := by
  refine ⟨inter_subset_left, ?_⟩
  rintro y hy z hz w hw ⟨a, b, ha, hb, hab, heq⟩
  have hw' : f w = f x := hw.2
  refine ⟨hy, le_antisymm (hm hy) ?_⟩
  by_contra! hlt
  have h := hf.2 hy hz ha.le hb.le hab
  rw [heq, hw'] at h
  have hlt' := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt ha)
    (mul_le_mul_of_nonneg_left (hm hz) hb.le)
  rw [← add_mul, hab, one_mul] at hlt'
  exact hlt'.not_ge h

/-- If a real-valued function is convex and continuous on a nonempty compact convex set in a
Hausdorff locally convex real topological vector space, it attains its maximum at an extreme
point of that set.

Sources: H. Bauer, “Minimalstellen von Funktionen und Extremalpunkte” (1958), continuous case. -/
theorem exists_isMaxOn_extremePoint [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] (hf : ConvexOn ℝ s f) (hc : ContinuousOn f s)
    (hs : IsCompact s) (hne : s.Nonempty) : ∃ x ∈ s.extremePoints ℝ, IsMaxOn f s x := by
  obtain ⟨u, hu, hm⟩ := hs.exists_isMaxOn hne hc
  have he := maximumLevel_isExtreme hf hm
  have hk := hs.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hs.isClosed
    (isClosed_singleton : IsClosed {f u})) he.subset
  obtain ⟨x, hx⟩ := hk.extremePoints_nonempty ⟨u, hu, rfl⟩
  have hxu : f x = f u := (extremePoints_subset hx).2
  refine ⟨x, he.extremePoints_subset_extremePoints hx, ?_⟩
  intro y hy
  exact (hm hy).trans_eq hxu.symm

/-- If a real-valued convex function on a convex subset of a real topological vector space
attains a maximum at `x` and has a strictly smaller value somewhere in the set, `x` is on the
boundary relative to the affine span of the set. Compactness and continuity are not required.

Sources: Y. Hu, J. Zylberberg and E. Shea-Brown, PLoS Computational Biology 10 (2014),
Theorem 2 (convex maximum argument); the intrinsic form is derived here. -/
theorem isMaxOn_mem_intrinsicFrontier [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] (hf : ConvexOn ℝ s f) {x : E} (hx : x ∈ s) (hm : IsMaxOn f s x)
    (hn : ∃ y ∈ s, f y < f x) : x ∈ intrinsicFrontier ℝ s := by
  rw [← intrinsicClosure_sdiff_intrinsicInterior]
  refine ⟨subset_intrinsicClosure hx, ?_⟩
  rintro ⟨x', hi, rfl⟩
  obtain ⟨y, hy, hlt⟩ := hn
  let g := AffineMap.lineMap (k := ℝ) y (x' : E)
  let p (t : ℝ) : affineSpan ℝ s :=
    ⟨g t, AffineMap.lineMap_mem t (subset_affineSpan ℝ s hy) x'.property⟩
  have hp : Continuous p := AffineMap.lineMap_continuous.subtype_mk _
  have h1 : p 1 = x' := Subtype.ext (AffineMap.lineMap_apply_one ..)
  obtain ⟨t, ht, hpt⟩ := (hp.tendsto' 1 x' h1).eventually_mem
    (mem_interior_iff_mem_nhds.mp hi) |>.exists_gt
  have hseg : (x' : E) ∈ openSegment ℝ y (g t) := by
    rw [← show g 0 = y from AffineMap.lineMap_apply_zero .., ← image_openSegment]
    exact ⟨1, Ioo_subset_openSegment ⟨zero_lt_one, ht⟩, AffineMap.lineMap_apply_one ..⟩
  have hlev := (maximumLevel_isExtreme hf hm).left_mem_of_mem_openSegment hy
    (show g t ∈ s from hpt) (show (x' : E) ∈ s ∩ f ⁻¹' {f x'} from ⟨hx, rfl⟩) hseg
  exact hlt.ne hlev.2

end ConvexOn
