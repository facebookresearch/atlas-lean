/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Mechanics.PoinsotRegions
import Mathlib.Tactic.NormNum

/-!
# Signs and components on the momentum sphere of radius five

The two off-axis momenta `(4,0,3)` and `(3,0,4)` lie on opposite sides of the critical
energy for moments `(1,3/2,3)`. Antipodal points have the same energy but belong to
different components.
-/

open Mechanics.Poinsot Set

namespace PhyslibExtTest.Mechanics.PoinsotRegions

private noncomputable def J : Fin 3 → ℝ := ![1, 3 / 2, 3]
private noncomputable def exterior := momentumSphere 5 \ momentumPolhode J 5 (5 ^ 2 / (2 * J 1))

example : connectedComponentIn exterior ![4, 0, 3] = region J 5 0 0 ∧
    connectedComponentIn exterior ![3, 0, 4] = region J 5 1 0 := by
  have h := (complementary_regions (a := 1) (b := 3 / 2) (c := 3) (r := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  constructor
  · apply (h 0 0).2.2.2.2
    norm_num [region, momentumSphere, momentumEnergy, axis, sign, dotProduct, Fin.sum_univ_three]
  · apply (h 1 0).2.2.2.2
    norm_num [region, momentumSphere, momentumEnergy, axis, sign, dotProduct, Fin.sum_univ_three]

example : ![-4, 0, -3] ∉ connectedComponentIn exterior ![4, 0, 3] := by
  have h := complementary_regions (a := 1) (b := 3 / 2) (c := 3) (r := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have mem : ![4, 0, 3] ∈ region J 5 0 0 := by
    norm_num [J, region, momentumSphere, momentumEnergy, axis, sign, dotProduct, Fin.sum_univ_three]
  have opposite : ![-4, 0, -3] ∈ region J 5 0 1 := by
    norm_num [J, region, momentumSphere, momentumEnergy, axis, sign, dotProduct, Fin.sum_univ_three]
  have eq : connectedComponentIn exterior ![4, 0, 3] = region J 5 0 0 :=
    (h.1 0 0).2.2.2.2 _ mem
  rw [eq]
  exact Set.disjoint_left.mp (h.2.2 0 1 0 0 (by decide)) opposite

end PhyslibExtTest.Mechanics.PoinsotRegions
