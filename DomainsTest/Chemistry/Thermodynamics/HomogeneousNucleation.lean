/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.Thermodynamics.HomogeneousNucleation
import Mathlib.Tactic.NormNum

/-!
# Tests for the homogeneous nucleation barrier

With $\Delta G_v = -2$ and $\gamma = 1$, the critical radius is $r^* = 1$ and the barrier is
$W^* = 4\pi/3$; the free energy vanishes at $r = 0$, and $W(2) = -16\pi/3$ lies below the
barrier.
-/

namespace DomainsTest.Chemistry.Thermodynamics.HomogeneousNucleation

open scoped NNReal
open WantedExt.Chemistry Domains.Chemistry.Thermodynamics.HomogeneousNucleation

-- No nucleus, no free-energy change.
example : (sphericalCapillarityFreeEnergy (-2) 1 (by norm_num) (by norm_num)).1 0 = 0 :=
  (sphericalCapillarityFreeEnergy (-2) 1 (by norm_num) (by norm_num)).2.2

-- The critical radius is `1` and the barrier is `4 π / 3`.
example : ((-2 * (1 : ℝ) / -2).toNNReal = 1) ∧
    (sphericalCapillarityFreeEnergy (-2) 1 (by norm_num) (by norm_num)).1 1 =
      4 * Real.pi / 3 := by
  have hr : (-2 * (1 : ℝ) / -2).toNNReal = 1 := by norm_num
  obtain ⟨-, -, -, -, -, -, -, -, hval, -⟩ := critical_radius_and_barrier (-2) 1 (by norm_num)
    (by norm_num)
  refine ⟨hr, ?_⟩
  simp only [hr] at hval
  rw [hval]
  ring

-- The radius `2` lies on the falling side: `W 2 < W 1`.
example : (sphericalCapillarityFreeEnergy (-2) 1 (by norm_num) (by norm_num)).1 2 <
    (sphericalCapillarityFreeEnergy (-2) 1 (by norm_num) (by norm_num)).1 1 := by
  have hr : (-2 * (1 : ℝ) / -2).toNNReal = 1 := by norm_num
  obtain ⟨-, -, -, -, -, -, -, hmax, -, -⟩ := critical_radius_and_barrier (-2) 1 (by norm_num)
    (by norm_num)
  simp only [hr] at hmax
  exact hmax 2 (by norm_num)

-- The value `W 2 = -16 π / 3`, from the defining equation.
example : (sphericalCapillarityFreeEnergy (-2) 1 (by norm_num) (by norm_num)).1 2 =
    -16 * Real.pi / 3 := by
  rw [(sphericalCapillarityFreeEnergy (-2) 1 (by norm_num) (by norm_num)).2.1 2]
  push_cast
  ring

end DomainsTest.Chemistry.Thermodynamics.HomogeneousNucleation
