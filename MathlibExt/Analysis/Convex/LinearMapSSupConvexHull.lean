/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Convex.Hull

/-!
# Suprema of linear functionals over convex hulls

A linear functional `f : E →ₗ[ℝ] ℝ` that is bounded above on a nonempty set `S` has the same
supremum on `convexHull ℝ S` as on `S`: `f '' convexHull ℝ S = convexHull ℝ (f '' S)`, and every
point of the convex hull of a set of reals is below some point of the set.

## Main results

* `LinearMap.sSup_image_convexHull`
-/

@[expose] public section

open Set

/-- If `f` is a real linear functional bounded above on the nonempty set `S`, then
`sSup (f '' convexHull ℝ S) = sSup (f '' S)`. -/
theorem LinearMap.sSup_image_convexHull {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : E →ₗ[ℝ] ℝ) (S : Set E) (hne : S.Nonempty) (hbdd : BddAbove (f '' S)) :
    sSup (f '' (convexHull ℝ S)) = sSup (f '' S) := by
  rw [LinearMap.image_convexHull]
  set T := f '' S
  have hneT : T.Nonempty := hne.image f
  have hub : ∀ b ∈ upperBounds T, ∀ x ∈ convexHull ℝ T, x ≤ b := fun b hb _ hx =>
    convexHull_min (fun _ hy => hb hy) (convex_Iic b) hx
  apply le_antisymm
  · exact csSup_le (convexHull_nonempty_iff.mpr hneT) (hub _ fun _ hy => le_csSup hbdd hy)
  · obtain ⟨b, hb⟩ := hbdd
    exact csSup_le_csSup ⟨b, hub b hb⟩ hneT (subset_convexHull ℝ T)
