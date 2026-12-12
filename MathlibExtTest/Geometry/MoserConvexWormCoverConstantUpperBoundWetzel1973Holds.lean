/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MoserConvexWormCoverConstantUpperBoundWetzel1973Holds
import Mathlib.Analysis.Real.Pi.Bounds
import MathlibExt.Geometry.MoserWormCover.HalfSemidisk
import MathlibExt.Geometry.MoserWormCover.UpperBoundPiOverFour

/-!
# Tests for the upper bound 0.34501 on the convex worm cover constant

The bound beats Meir's semidisk bound `π / 8`, transfers to the nonconvex worm cover constant,
and yields a convex universal cover of area less than `0.3451`, hence one strictly smaller than
the half-disk `halfSemidisk` (area `π / 8`) and than the disk `halfDisk` (area `π / 4`).
-/

namespace MathlibExtTest.Geometry.MoserConvexWormCoverConstantUpperBoundWetzel1973Holds

open MeasureTheory MoserConvexWormCoverConstant

example : upperBoundWetzel1973 := upperBoundWetzel1973_holds

-- The new bound is strictly below the semidisk bound `π / 8 > 0.3925`.
example : convexWormCoverConstant < Real.pi / 8 :=
  lt_of_le_of_lt upperBoundWetzel1973_holds (by linarith [Real.pi_gt_d2])

-- The nonconvex constant is at most the convex one, so it obeys the same bound.
example : nonconvexWormCoverConstant ≤ 34501 / 100000 :=
  nonconvex_le_convex.trans upperBoundWetzel1973_holds

-- Some convex universal cover has area below `0.3451`.
example : ∃ Ω : Set ℂ, IsConvexUniversalCover Ω ∧ volume Ω < ENNReal.ofReal (3451 / 10000) := by
  have hreal : convexCoverAreaInfimum.toReal < 3451 / 10000 := by
    have h : convexWormCoverConstant ≤ 34501 / 100000 := upperBoundWetzel1973_holds
    unfold convexWormCoverConstant at h
    linarith
  have h : convexCoverAreaInfimum < ENNReal.ofReal (3451 / 10000) := by
    rw [← ENNReal.ofReal_toReal convexCoverAreaInfimum_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hreal
  obtain ⟨a, ⟨Ω, hΩ, rfl⟩, ha⟩ := sInf_lt_iff.mp h
  exact ⟨Ω, hΩ, ha⟩

-- Neither the semidisk nor the disk of diameter one has least area among convex covers.
example : ∃ Ω : Set ℂ, IsConvexUniversalCover Ω ∧ volume Ω < volume halfSemidisk ∧
    volume Ω < volume halfDisk := by
  have hreal : convexCoverAreaInfimum.toReal < Real.pi / 8 := by
    have h : convexWormCoverConstant ≤ 34501 / 100000 := upperBoundWetzel1973_holds
    unfold convexWormCoverConstant at h
    linarith [Real.pi_gt_d2]
  have h : convexCoverAreaInfimum < ENNReal.ofReal (Real.pi / 8) := by
    rw [← ENNReal.ofReal_toReal convexCoverAreaInfimum_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hreal
  obtain ⟨a, ⟨Ω, hΩ, rfl⟩, ha⟩ := sInf_lt_iff.mp h
  refine ⟨Ω, hΩ, by rwa [halfSemidisk_volume], ?_⟩
  rw [halfDisk_volume]
  exact ha.trans_le (ENNReal.ofReal_le_ofReal (by linarith [Real.pi_pos]))

end MathlibExtTest.Geometry.MoserConvexWormCoverConstantUpperBoundWetzel1973Holds
