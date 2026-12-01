/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import WantedExt.Geometry.SymmetricMahlerVolumeWanted
public import MathlibExt.MeasureTheory.Measure.CoordinateCube
public import MathlibExt.Analysis.InnerProductSpace.CoordinateCubePolar
public import MathlibExt.MeasureTheory.Measure.CoordinateCrossPolytope

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MathlibExt.Geometry.SymmetricMahlerVolumeWanted

/-- The actual origin polar of the coordinate cube has volume `2^n/n!`.
This is the polar-volume identity in optimizationproblems `constants/25a.md`, line 44. -/
theorem volume_polarBody_coordinateCube (n : ℕ) (hn : 0 < n) :
    volume (MetaMathlibExt.polarSet {x : AmbientSpace n | ∀ i, |x i| ≤ 1}) =
      (2 : ℝ≥0∞) ^ n / (n.factorial : ℝ≥0∞) := by
  change volume (MetaMathlibExt.polarSet
    {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i| ≤ 1}) = _
  rw [← ConvexCovering.coordinateCube_eq_absSet,
    MetaMathlibExt.polarSet_coordinateCube n,
    MetaMathlibExt.volume_coordinateCrossPolytope n hn]

/-- The factorial-normalized volume product of the actual cube is `4^n`.
This is the cube-product identity in optimizationproblems `constants/25a.md`, line 44. -/
theorem normalizedVolumeProduct_coordinateCube (n : ℕ) (hn : 0 < n) :
    (n.factorial : ℝ≥0∞) * volume {x : AmbientSpace n | ∀ i, |x i| ≤ 1} *
      volume (MetaMathlibExt.polarSet {x : AmbientSpace n | ∀ i, |x i| ≤ 1}) = (4 : ℝ≥0∞) ^ n := by
  have hpolar : volume (MetaMathlibExt.polarSet (ConvexCovering.coordinateCube n)) =
      (2 : ℝ≥0∞) ^ n / (n.factorial : ℝ≥0∞) := by
    rw [ConvexCovering.coordinateCube_eq_absSet]
    exact volume_polarBody_coordinateCube n hn
  rw [(ConvexCovering.coordinateCube_eq_absSet n).symm,
    MetaMathlibExt.volume_coordinateCube n, hpolar,
    mul_comm (n.factorial : ℝ≥0∞) ((2 : ℝ≥0∞) ^ n), mul_assoc,
    ENNReal.mul_div_cancel (by positivity) (by simp), ← mul_pow]
  norm_num

end MathlibExt.Geometry.SymmetricMahlerVolumeWanted
