/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Mechanics.PoinsotRegular
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Regular Poinsot component checks

Exercise both coordinate orders and both lift signs, and the ray condition on a
nonstationary level of the sphere of radius five.
-/

open Mechanics.Poinsot Set

namespace PhyslibExtTest.Mechanics.PoinsotRegular

example : regularLoop 5 3 2 0 1 0 = ![-4, 3, 0] := by
  have h : Real.sqrt 16 = 4 :=
    (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
  funext j
  fin_cases j <;> norm_num [regularLoop, sign, h]

example : regularLoop 5 2 3 1 0 (Real.pi / 2) = ![0, 3, 4] := by
  have h : Real.sqrt 16 = 4 :=
    (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
  funext j
  fin_cases j <;> norm_num [regularLoop, sign, h]

private noncomputable def J : Fin 3 → ℝ := ![1, 3 / 2, 3]

-- A positive ray along the third coordinate meets the component exactly once.
example : ∃! M : Fin 3 → ℝ,
    M ∈ connectedComponentIn (momentumPolhode J 5 (momentumEnergy J ![4, 0, 3])) ![4, 0, 3] ∧
    M 1 = 0 ∧ 0 < M 2 := by
  have m : ![4, 0, 3] ∈ region J 5 0 0 := by
    norm_num [J, region, momentumSphere, momentumEnergy, axis, sign, dotProduct, Fin.sum_univ_three]
  have ne : ![(4 : ℝ), 0, 3] ≠ axisPoint 5 0 0 := by
    intro h
    have e := congrFun h 2
    norm_num [axisPoint, axis] at e
  have g := regular_geometry (a := 1) (b := 3 / 2) (c := 3) (r := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) m ne
  have u := g.2.2.2.1 0 1 (by norm_num)
  simpa [J, and_comm, and_left_comm, and_assoc] using u

-- On the other energy side the component still has a circle parametrization.
example : Nonempty (Circle ≃ₜ connectedComponentIn
    (momentumPolhode J 5 (momentumEnergy J ![3, 0, -4])) ![3, 0, -4]) := by
  have m : ![3, 0, -4] ∈ region J 5 1 1 := by
    norm_num [J, region, momentumSphere, momentumEnergy, axis, sign, dotProduct, Fin.sum_univ_three]
  have ne : ![(3 : ℝ), 0, -4] ≠ axisPoint 5 1 1 := by
    intro h
    have e := congrFun h 0
    norm_num [axisPoint, axis] at e
  exact (regular_geometry (a := 1) (b := 3 / 2) (c := 3) (r := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) m ne).2.2.1

end PhyslibExtTest.Mechanics.PoinsotRegular
