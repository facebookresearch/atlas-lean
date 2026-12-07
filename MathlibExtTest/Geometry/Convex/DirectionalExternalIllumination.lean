/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Convex.CubeCovering
import MathlibExt.Geometry.Convex.IlluminationInteriorCovering
import MathlibExt.Geometry.Convex.IlluminationInteriorEquivalence
import MathlibExt.Geometry.Convex.UniformSymmetricExternalIllumination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

open ConvexCovering Metric Set

-- On the closed unit ball in dimension one, the tip at 1 can be lit from direction -1
-- or from the point 2. In both cases a unit step along the inward ray reaches 0.
example :
    let x := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let K := closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1
    DirectionIlluminates K (-x) x ∧ ExternalPointIlluminates K ((2 : ℝ) • x) x := by
  dsimp only
  let x := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hx : ‖x‖ = 1 := by simp [x]
  have hfront : x ∈ frontier (closedBall 0 1) := by
    rw [frontier_closedBall 0 (by norm_num : (1 : ℝ) ≠ 0)]
    simpa [mem_sphere, dist_zero_right] using hx
  have hcenter : (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior (closedBall 0 1) :=
    mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 zero_lt_one)
  constructor
  · refine (directionIlluminates_iff_nonnegativeRay _ _ _).mpr
      ⟨hfront, by simp, 1, zero_le_one, ?_⟩
    simpa using hcenter
  · refine (externalPointIlluminates_iff_inwardRay _ _ _).mpr ⟨?_, hfront, 1, zero_lt_one, ?_⟩
    · rw [mem_closedBall, dist_zero_right, norm_smul, hx]
      norm_num
    · rw [show x + (1 : ℝ) • (x - (2 : ℝ) • x) = 0 by module]
      exact hcenter

-- The eight interior translates of the three-dimensional cube give eight directions;
-- the new equivalence turns those into eight exterior light sources.
example : IlluminatedByExternalPoints (coordinateCube 3) 8 :=
  (directionalExternalFormulationsEquivalent 3 (by decide) _ (coordinateCube_isConvexBody 3) 8).mp
    ((directionalInteriorFormulationsEquivalent 3 (by decide) _ (coordinateCube_isConvexBody 3) 8).mpr
      coordinateCube_three_coveredByInteriorTranslates)

-- Eight exterior point sources are necessary as well as sufficient for the cube.
example : externalPointIlluminationNumber (coordinateCube 3) = (8 : WithTop ℕ) := by
  rw [← directionalExternalIlluminationNumbersEqual 3 (by decide) _ (coordinateCube_isConvexBody 3),
    directionalInteriorCoveringNumbersEqual 3 (by decide) _ (coordinateCube_isConvexBody 3)]
  exact coordinateCube_three_translateCoveringNumber
