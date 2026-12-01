/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import WantedExt.Geometry.SymmetricMahlerVolumeWanted.Helper.Basic
public import MathlibExt.Analysis.InnerProductSpace.PolarSet
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MathlibExt.Geometry.SymmetricMahlerVolumeWanted

/-- The one-dimensional source cube is the Euclidean closed unit ball. -/
private theorem volume_closedUnitBall_fin_one :
    volume (Metric.closedBall (0 : AmbientSpace 1) 1) = (2 : ℝ≥0∞) := by
  rw [EuclideanSpace.volume_closedBall]
  norm_num
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
  have hsqrt : √Real.pi ≠ 0 := by positivity
  have hquot : √Real.pi / ((1 / 2 : ℝ) * √Real.pi) = 2 := by
    field_simp
  rw [hquot]

end MathlibExt.Geometry.SymmetricMahlerVolumeWanted

open MeasureTheory
open scoped ENNReal

namespace MathlibExt.Geometry.SymmetricMahlerVolumeWanted

/-- The actual one-dimensional unit ball bounds the optimal Mahler base by four. -/
theorem mahlerVolumeProductConstant_le_four :
    mahlerVolumeProductConstant ≤ (4 : ℝ≥0∞) := by
  have hsymm : MetaMathlibExt.IsOriginSymmetric (Metric.closedBall (0 : AmbientSpace 1) 1) := by
    intro x
    simp
  have h := isAdmissibleMahlerBase_mahlerVolumeProductConstant 1 (by decide)
    (Metric.closedBall (0 : AmbientSpace 1) 1)
    (convex_closedBall _ _) (ProperSpace.isCompact_closedBall _ _)
    (Metric.ball_subset_interior_closedBall (by simp)) hsymm
  have hp : MetaMathlibExt.polarSet (Metric.closedBall (0 : AmbientSpace 1) 1) =
      Metric.closedBall (0 : AmbientSpace 1) 1 := MetaMathlibExt.polarSet_closedUnitBall
  rw [hp, volume_closedUnitBall_fin_one] at h
  norm_num at h
  exact h

end MathlibExt.Geometry.SymmetricMahlerVolumeWanted

open scoped ENNReal

namespace MathlibExt.Geometry.SymmetricMahlerVolumeWanted

/-- The optimal Mahler base is finite, by its concrete bound by four. -/
theorem mahlerVolumeProductConstant_ne_top : mahlerVolumeProductConstant ≠ ∞ := by
  intro htop
  have h := mahlerVolumeProductConstant_le_four
  rw [htop] at h
  norm_num at h

end MathlibExt.Geometry.SymmetricMahlerVolumeWanted
