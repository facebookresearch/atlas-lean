/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Mechanics.PoinsotEnergy
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Sharp and degenerate Poinsot energy levels

Test the attainable interval, its collapse at a spherical inertia tensor, a repeated
extremal moment and the distinction between the critical sections and their intersection.
-/

open Mechanics.Poinsot
open scoped Matrix

namespace PhyslibExtTest.Mechanics.PoinsotEnergy

example (T : ℝ) : (momentumPolhode ![1, 2, 4] 2 T).Nonempty ↔ 1 / 2 ≤ T ∧ T ≤ 2 := by
  rw [momentumPolhode_nonempty_iff (by norm_num) (by norm_num) (by norm_num)]
  norm_num

example (T : ℝ) : (momentumPolhode ![2, 2, 2] 2 T).Nonempty ↔ T = 1 := by
  rw [momentumPolhode_nonempty_iff (by norm_num) le_rfl le_rfl]
  norm_num [le_antisymm_iff, and_comm]

-- A maximizer that is on neither of the two coordinate axes in its eigenspace.
example : ![3, 4, 0] ∈ Module.End.eigenspace
    (Matrix.toLin' (Matrix.diagonal ![(1 : ℝ), 1, 2])) 1 := by
  have mem : ![3, 4, 0] ∈ momentumPolhode ![1, 1, 2] 5 (25 / 2) := by
    norm_num [momentumPolhode, momentumSphere, energyEllipsoid, Matrix.vec3_dotProduct,
      Fin.sum_univ_three]
  exact (momentumPolhode_endpoints (by norm_num) le_rfl (by norm_num) mem).2.mp (by norm_num)

-- The point (2,1,2) lies at the intermediate energy but is not stationary.
example : ![2, 1, 2] ∈ momentumPolhode ![1, 3 / 2, 3] 3 (3 ^ 2 / (2 * (3 / 2))) ∧
    momentumField ![1, 3 / 2, 3] ![2, 1, 2] ≠ 0 := by
  constructor
  · norm_num [momentumPolhode, momentumSphere, energyEllipsoid, dotProduct, Fin.sum_univ_three]
  · intro h
    have g := congrFun h 1
    norm_num [momentumField, cross_apply] at g

example (r : ℝ) : separatrix ![1, 2, 4] r 0 ∩ separatrix ![1, 2, 4] r 1 =
    {![0, r, 0], ![0, -r, 0]} :=
  (critical_momentumPolhode (a := 1) (b := 2) (c := 4)
    (by norm_num) (by norm_num) (by norm_num) r).2.1

end PhyslibExtTest.Mechanics.PoinsotEnergy
