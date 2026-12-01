/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.LinearDifferenceStability
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Filter
open scoped Matrix.Norms.Operator Topology

namespace MathlibExtTest.Analysis.ODE.LinearDifferenceStability

open MathlibExt.Analysis.ODE.LinearDifferenceStability

private def nilpotentStep : Matrix (Fin 2) (Fin 2) ℝ := !![0, 2; 0, 0]

private theorem nilpotentStep_sq : nilpotentStep ^ 2 = 0 := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [nilpotentStep, Matrix.mul_apply, Fin.sum_univ_two]

-- The map can enlarge one step by a factor of two, so it is not a one-step contraction.
example : (2 : ℝ) ≤ ‖nilpotentStep‖ := by
  simpa [nilpotentStep] using Matrix.norm_apply_le_linfty_opNorm nilpotentStep 0 1

-- Despite the transient growth, the second iterate and all subsequent iterates vanish.
-- This supplies the convergence hypothesis without using any spectral stability result.
example : HasGeometricPowerBound nilpotentStep := by
  apply (hasGeometricPowerBound_iff_tendsto_pow_mulVec nilpotentStep).mpr
  intro v
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
  have h : k = k - 2 + 2 := by omega
  conv_rhs => rw [h, pow_add, nilpotentStep_sq, mul_zero, Matrix.zero_mulVec]

private def quarterTurn : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

-- A real rotation has an eigenvalue I of modulus one after complexification.
-- This rules out accepting the closed unit disk or checking real eigenvalues alone.
example : ¬ HasGeometricPowerBound quarterTurn := by
  intro h
  have rootI : (quarterTurn.map Complex.ofReal).charpoly.IsRoot Complex.I := by
    rw [Polynomial.IsRoot, Matrix.eval_charpoly, Matrix.det_fin_two]
    simp [quarterTurn, Matrix.scalar_apply, Matrix.sub_apply]
  have hi := (real_roots_iff_hasGeometricPowerBound quarterTurn).mpr h Complex.I rootI
  simp at hi

end MathlibExtTest.Analysis.ODE.LinearDifferenceStability
