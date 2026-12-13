/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.EntanglingPower

noncomputable section
open Matrix PhyslibExt.QuantumInfo.EntanglingPower
namespace PhyslibExtTest.QuantumInfo.EntanglingPower

-- Orthogonally varying the single-qubit input bases does not change the sphere average.
-- This interior triple has contributions 3/32 from each of the two products in (8).
example : entanglingPower (Matrix.unitary_kron Qubit.H Qubit.S *
    cartan ![Real.pi / 6, Real.pi / 4, Real.pi / 3] * Matrix.unitary_kron Qubit.T Qubit.X) =
      13 / 72 := by
  rw [cartan_value]; simp [Fin.prod_univ_three, Real.cos_pi_div_six, Real.cos_pi_div_four,
    Real.cos_pi_div_three, Real.sin_pi_div_six, Real.sin_pi_div_four, Real.sin_pi_div_three,
    div_pow]
  norm_num [Real.sq_sqrt]

-- The square-root-SWAP Cartan triple gives 1/6; the SWAP triple gives zero, even though
-- it has three nonzero angles. These distinguish linear entropy from twice linear entropy.
private lemma bare (c : Fin 3 → ℝ) : entanglingPower (cartan c)=
    (2 / 9) * (1 - (∏ i, Real.cos (c i) ^ 2) - (∏ i, Real.sin (c i) ^ 2)) := by
  simpa only [Matrix.unitary_kron_one_one, one_mul, mul_one] using cartan_value c 1 1 1 1
example : entanglingPower (cartan ![Real.pi / 4, Real.pi / 4, Real.pi / 4]) = 1 / 6 := by
  rw [bare]; norm_num [Fin.prod_univ_three, Real.cos_pi_div_four, Real.sin_pi_div_four, div_pow]
example : entanglingPower (cartan ![Real.pi / 2, Real.pi / 2, Real.pi / 2]) = 0 := by
  rw [bare]; simp [Fin.prod_univ_three]

-- Both endpoints are powers of actual gates, not unattained bounds.
example : entanglingPower 1 = 0 ∧ entanglingPower (cartan ![Real.pi / 2, 0, 0]) = 2 / 9 :=
  cartan_range.2
-- A nonendpoint value follows from the full range with no basis choices supplied by the user.
example : ∃ c, entanglingPower (cartan c) = 1 / 9 := by
  change (1 / 9 : ℝ) ∈ Set.range _; rw [cartan_range.1]; constructor <;> norm_num

end PhyslibExtTest.QuantumInfo.EntanglingPower
