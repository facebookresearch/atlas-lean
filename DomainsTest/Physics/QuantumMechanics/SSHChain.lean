/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.QuantumMechanics.SSHChain
import Mathlib.Tactic.NormNum

open Domains.Physics.QuantumMechanics.SSHChain
open scoped lp PauliMatrix

-- With only intercell hopping, B in cell -1 couples to A in cell 0, not A in cell -2.
example : hamiltonian 0 0 2 (lp.single 2 ((-1 : ℤ), (1 : Fin 2)) (1 : ℂ)) (0, 0) = -2 := by
  rw [hamiltonian_apply_A]
  norm_num [lp.single_apply]

example : hamiltonian 0 0 2 (lp.single 2 ((-1 : ℤ), (1 : Fin 2)) (1 : ℂ)) (-2, 0) = 0 := by
  rw [hamiltonian_apply_A]
  norm_num [lp.single_apply]

-- The reverse intercell term couples A in cell 1 back to B in cell 0.
example : hamiltonian 0 0 (-2) (lp.single 2 ((1 : ℤ), (0 : Fin 2)) (1 : ℂ)) (0, 1) = 2 := by
  rw [hamiltonian_apply_B]
  norm_num [lp.single_apply]

-- At phase π/2 the two off-diagonal entries have opposite signs.
example : blochMatrix 1 0 0 1 (Real.pi / 4) 0 1 = Complex.I := by
  have hθ : Real.pi / 4 * 2 = Real.pi / 2 := by ring
  rw [blochMatrix_eq_pauli]
  simp only [mul_one, hθ, Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num [PauliMatrix.pauliMatrix]

example : blochMatrix 1 0 0 1 (Real.pi / 4) 1 0 = -Complex.I := by
  have hθ : Real.pi / 4 * 2 = Real.pi / 2 := by ring
  rw [blochMatrix_eq_pauli]
  simp only [mul_one, hθ, Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num [PauliMatrix.pauliMatrix]

-- With a nonzero on-site energy, chiral symmetry requires subtracting the on-site term.
example : σ3 * blochMatrix 1 1 0 0 0 * σ3 ≠ -blochMatrix 1 1 0 0 0 := by
  have h : blochMatrix 1 1 0 0 0 = 1 := by
    rw [blochMatrix_eq_pauli]
    norm_num
  rw [h, mul_one, PauliMatrix.pauliMatrix_mul_self]
  intro e
  have h00 := congrFun (congrFun e 0) 0
  norm_num [Matrix.one_apply] at h00
