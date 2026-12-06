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
