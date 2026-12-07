/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MoserWormCover.MinimalConvexCover

open MeasureTheory Set MoserConvexWormCoverConstant

-- The infimum is itself an admissible area, no larger than that of *any* convex cover.
example : IsLeast convexCoverAreas (ENNReal.ofReal convexWormCoverConstant) := by
  obtain ⟨Ω, hΩ, he⟩ := minimalConvexCoverExists_holds
  refine ⟨⟨Ω, hΩ, he⟩, ?_⟩
  rw [convexWormCoverConstant, ENNReal.ofReal_toReal convexCoverAreaInfimum_ne_top]
  intro a ha
  exact sInf_le ha

-- The witness is not an empty or collapsed cover: it contains both ends of a unit segment.
example : ∃ Ω : Set ℂ, volume Ω = ENNReal.ofReal convexWormCoverConstant ∧
    ∃ x ∈ Ω, ∃ y ∈ Ω, dist x y = 1 := by
  obtain ⟨Ω, hΩ, he⟩ := minimalConvexCoverExists_holds
  obtain ⟨θ, b, h⟩ := hΩ.2.2 straightUnitArc
  refine ⟨Ω, he, _, h 0, _, h 1, ?_⟩
  rw [(move_isometry θ b).dist_eq]
  norm_num [straightUnitArc, straightPath]

-- A reflected orthonormal frame cannot be the image of the standard frame under `move`.
example (θ : ℝ) (b : ℂ) :
    ¬ (move θ b 1 - move θ b 0 = 1 ∧ move θ b Complex.I - move θ b 0 = -Complex.I) := by
  rintro ⟨h₁, h₂⟩
  simp [move] at h₁ h₂
  rw [h₁, one_mul] at h₂
  have hi := congrArg Complex.im h₂
  norm_num at hi
