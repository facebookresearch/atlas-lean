/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.LebesgueUniversalCoveringWidth
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.NormNum

open MathlibExt.Geometry.LebesgueUniversalCoveringConstantWanted Set Metric

-- A universal cover must contain points one unit apart: apply the reduction to a segment,
-- which has empty interior in the plane.
example {Ω : Set Plane} (hne : Ω.Nonempty) (hconv : Convex ℝ Ω)
    (hcover : ∀ C : Set Plane, IsConstantWidthOne C → CoversCongruentCopy Ω C) :
    ∃ x ∈ Ω, ∃ y ∈ Ω, dist x y = 1 := by
  let u : Plane := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hu : dist 0 u = 1 := by simp [u]
  let K := convexHull ℝ ({0, u} : Set Plane)
  have h₀ : (0 : Plane) ∈ K := subset_convexHull ℝ _ (by simp)
  have h₁ : u ∈ K := subset_convexHull ℝ _ (by simp)
  have hd : diam K = 1 := by rw [show K = _ from rfl, convexHull_diam, diam_pair, hu]
  obtain ⟨e, he⟩ := (vrecica1981ConstantWidthOneSuffices_holds Ω hne hconv hcover).2.2 K
    ⟨⟨0, h₀⟩, convex_convexHull .., hd⟩
  exact ⟨e 0, he (mem_image_of_mem e h₀), e u, he (mem_image_of_mem e h₁), (e.dist_eq ..).trans hu⟩

-- A nonclosed input is also covered; its diameter is a supremum, not a maximum.
example {Ω : Set Plane} (hne : Ω.Nonempty) (hconv : Convex ℝ Ω)
    (hcover : ∀ C : Set Plane, IsConstantWidthOne C → CoversCongruentCopy Ω C) :
    CoversCongruentCopy Ω (ball (0 : Plane) (1 / 2)) := by
  apply (vrecica1981ConstantWidthOneSuffices_holds Ω hne hconv hcover).2.2
  refine ⟨⟨0, mem_ball_self (by norm_num)⟩, convex_ball _ _, ?_⟩
  rw [diam_ball_eq _ (by norm_num)]
  norm_num

-- A point has width `0` in every direction.
example (x u : Plane) : directionalWidth {x} u = 0 := by
  simp [directionalWidth]

-- Directions are not normalised: the unit segment `[0, e]` has width `2` in direction `2 • e`.
example : directionalWidth (segment ℝ 0 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
    ((2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 2 := by
  set e : Plane := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hf : (fun x : Plane => inner ℝ ((2 : ℝ) • e) x) =
      ((innerₛₗ ℝ ((2 : ℝ) • e)).toAffineMap : Plane → ℝ) := by
    funext x
    simp [real_inner_smul_left]
  have h0 : (innerₛₗ ℝ ((2 : ℝ) • e)).toAffineMap 0 = 0 := by simp
  have h2 : (innerₛₗ ℝ ((2 : ℝ) • e)).toAffineMap e = 2 := by
    simp [e]
  have himg : (fun x : Plane => inner ℝ ((2 : ℝ) • e) x) '' segment ℝ 0 e = Icc 0 2 := by
    rw [hf, image_segment, h0, h2, segment_eq_Icc (by norm_num)]
  simp only [directionalWidth, himg, csSup_Icc (by norm_num : (0 : ℝ) ≤ 2),
    csInf_Icc (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num
