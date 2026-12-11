/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.ReciprocalExponential

open Set Complex

-- The preimage of one is not an artifact of Lean's value for inversion at zero.
example : ∃ z : ℂ, z ≠ 0 ∧ ‖z‖ < 1 / 100 ∧ exp (1 / z) = 1 := by
  simpa only [one_div] using exists_exp_inv_eq_in_punctured_disk (w := 1) one_ne_zero
    (r := 1 / 100) (by norm_num)

-- A nonreal target already has infinitely many preimages in the same small punctured disk.
example : {z : ℂ | z ≠ 0 ∧ ‖z‖ < 1 / 100 ∧ exp z⁻¹ = I}.Infinite :=
  (infinite_exp_inv_fiber_in_disk_iff I (r := 1 / 100) (by norm_num)).mpr I_ne_zero

-- Conversely an infinite fiber cannot belong to the omitted value zero.
example : ¬ {z : ℂ | z ≠ 0 ∧ ‖z‖ < 1 ∧ exp z⁻¹ = 0}.Infinite := fun h =>
  (infinite_exp_inv_fiber_in_disk_iff 0 (r := 1) zero_lt_one).mp h rfl
