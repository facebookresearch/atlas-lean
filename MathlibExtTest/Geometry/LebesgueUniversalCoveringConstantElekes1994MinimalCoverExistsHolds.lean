/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.LebesgueUniversalCoveringConstantElekes1994MinimalCoverExistsHolds
import MathlibExt.Geometry.LebesgueUniversalCoveringHansen

/-! # Tests for the existence of a minimal universal convex cover -/

namespace MathlibExtTest.Geometry.LebesgueUniversalCoveringConstantElekes1994MinimalCoverExistsHolds

open MathlibExt.Geometry.LebesgueUniversalCoveringConstantWanted

-- Minimality: a minimal universal convex cover has area at most that of every universal convex
-- cover.
example : ∃ Ω : Set Plane, IsUniversalConvexCover Ω ∧
    ∀ Ω' : Set Plane, IsUniversalConvexCover Ω' → planarArea Ω ≤ planarArea Ω' := by
  obtain ⟨Ω, hΩ, harea⟩ := elekes1994MinimalCoverExists_holds
  exact ⟨Ω, hΩ, fun Ω' hΩ' => harea ▸ sInf_le ⟨Ω', hΩ', rfl⟩⟩

-- The closed disk of radius `1` about the origin is a universal convex cover: translating a
-- point of a set of diameter `1` to the origin moves the whole set into the disk.
private theorem isUniversalConvexCover_closedBall_one :
    IsUniversalConvexCover (Metric.closedBall (0 : Plane) 1) := by
  refine ⟨Metric.nonempty_closedBall.2 zero_le_one, convex_closedBall _ _, ?_⟩
  rintro K ⟨⟨p, hp⟩, -, hK⟩
  have hb : Bornology.IsBounded K := by
    by_contra h
    rw [Metric.diam_eq_zero_of_unbounded h] at hK
    exact zero_ne_one hK
  refine ⟨IsometryEquiv.subRight p, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [IsometryEquiv.subRight_apply, Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
  exact hK ▸ Metric.dist_le_diam_of_mem hb hx hp

-- On a concrete cover: a minimal universal convex cover has area at most that of the closed
-- disk of radius `1`, a universal convex cover that is not minimal.
example : ∃ Ω : Set Plane, IsUniversalConvexCover Ω ∧
    planarArea Ω ≤ planarArea (Metric.closedBall (0 : Plane) 1) := by
  obtain ⟨Ω, hΩ, harea⟩ := elekes1994MinimalCoverExists_holds
  exact ⟨Ω, hΩ, harea ▸ sInf_le ⟨_, isUniversalConvexCover_closedBall_one, rfl⟩⟩

-- Combined with the disk lower bound and Hansen's upper bound, a minimal universal convex
-- cover has area between `π/4` and `0.844137708398`.
example : ∃ Ω : Set Plane, IsUniversalConvexCover Ω ∧
    ENNReal.ofReal (Real.pi / 4) ≤ planarArea Ω ∧
      planarArea Ω ≤ ENNReal.ofReal 0.844137708398 := by
  obtain ⟨Ω, hΩ, harea⟩ := elekes1994MinimalCoverExists_holds
  exact ⟨Ω, hΩ, harea ▸ trivialUnitDiskLowerBound_holds,
    harea ▸ hansen1992CorrectedBBG2015UpperBound_holds⟩

-- The unit segment from the origin to the first basis vector is a nonempty convex set of
-- diameter `1`.
private theorem isUnitDiameterConvexSet_segment :
    IsUnitDiameterConvexSet (segment ℝ (0 : Plane) (EuclideanSpace.single 0 1)) := by
  refine ⟨⟨0, left_mem_segment ℝ _ _⟩, convex_segment _ _, ?_⟩
  rw [← convexHull_pair, convexHull_diam, Metric.diam_pair, dist_zero_left,
    PiLp.norm_single, norm_one]

-- A minimal universal convex cover, of area equal to the constant, contains a congruent copy
-- of the unit segment.
example : ∃ Ω : Set Plane, planarArea Ω = lebesgueUniversalCoveringConstant ∧
    ∃ e : Plane ≃ᵢ Plane, e '' segment ℝ (0 : Plane) (EuclideanSpace.single 0 1) ⊆ Ω := by
  obtain ⟨Ω, hΩ, harea⟩ := elekes1994MinimalCoverExists_holds
  exact ⟨Ω, harea, hΩ.2.2 _ isUnitDiameterConvexSet_segment⟩

end MathlibExtTest.Geometry.LebesgueUniversalCoveringConstantElekes1994MinimalCoverExistsHolds
