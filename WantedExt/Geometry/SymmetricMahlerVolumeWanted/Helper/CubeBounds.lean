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

end MathlibExt.Geometry.SymmetricMahlerVolumeWanted

