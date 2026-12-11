/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.StatisticalMechanics.VanHoveConvergence
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Van Hove convergence on expanding disks

The tests apply `WantedExt.StatisticalMechanics.vanHove_convergence_equivalence`
in each direction to closed disks of radius `n + 1` in two-dimensional Euclidean
space. Boundedness, null-measurability, and positive volume are verified for every
disk.

## References

D. Ruelle, *Statistical Mechanics: Rigorous Results*, W. A. Benjamin, 1969,
Chapter 2, Definition 2.1.1, https://doi.org/10.1142/4090; M. E. Fisher, "The free
energy of a macroscopic system", *Archive for Rational Mechanics and Analysis* 17
(1964), 377–410, §2, https://doi.org/10.1007/BF00250473.
-/

open Filter MeasureTheory WantedExt.StatisticalMechanics

namespace MathlibExtTest.StatisticalMechanics.VanHoveConvergence

private noncomputable def disks (n : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 ((n : ℝ) + 1)

private theorem disks_bounded (n : ℕ) : Bornology.IsBounded (disks n) :=
  Metric.isBounded_closedBall

private theorem disks_measurable (n : ℕ) : NullMeasurableSet (disks n) volume :=
  Metric.isClosed_closedBall.measurableSet.nullMeasurableSet

private theorem disks_positive (n : ℕ) : 0 < volume (disks n) := by
  exact Metric.measure_closedBall_pos volume 0
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)

example (h : vanHoveConvergence 2 disks) (r : ℝ) (hr : 0 < r) :
    Tendsto (fun n => (volume (boundaryCollar 2 r (disks n))).toReal /
      (volume (disks n)).toReal) atTop (nhds 0) := by
  exact ((vanHove_convergence_equivalence 2 disks disks_bounded disks_measurable
    disks_positive).mp h).2 r hr

example (h : vanHoveCollarCriterion 2 disks) (a : ℝ) (ha : 0 < a) :
    Tendsto (fun n => a ^ 2 *
      ((outerCubeCount 2 a (disks n) - innerCubeCount 2 a (disks n) : ℕ) : ℝ) /
        (volume (disks n)).toReal) atTop (nhds 0) := by
  exact ((vanHove_convergence_equivalence 2 disks disks_bounded disks_measurable
    disks_positive).mpr h).2.2.2.2 a ha

end MathlibExtTest.StatisticalMechanics.VanHoveConvergence
