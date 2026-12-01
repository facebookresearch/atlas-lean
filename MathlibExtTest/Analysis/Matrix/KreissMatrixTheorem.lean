/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Matrix.KreissMatrixTheorem
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Imported regressions for the genuine resolvent and spectral-point convention. -/

open scoped Matrix.Norms.L2Operator
open MathlibExt.Kreiss

private theorem one_power_bound (n : ℕ) : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) ^ n‖ ≤ 1 := by
  rw [one_pow, norm_one]

-- The point 2 is nonsingular for the identity, with upper bound 1 / (2 - 1) = 1.
example : (2 : ℂ) ∈ resolventSet ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    ‖resolvent (1 : Matrix (Fin 2) (Fin 2) ℂ) (2 : ℂ)‖ ≤ 1 := by
  have h := matrix_resolvent_le_of_power_bounded one_power_bound
    (z := (2 : ℂ)) (by norm_num [Complex.norm_natCast])
  norm_num [Complex.norm_natCast] at h
  exact h

-- A spectral point belongs even though the totalized inverse there is zero.
example : (1 : ℂ) ∈ pseudospectrum (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 / 4) := by
  apply Or.inl
  simp

-- For ε = 1/2 the disc bound excludes z = 2, also for the identity matrix.
example : (2 : ℂ) ∉ pseudospectrum (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 / 2) := by
  let _ : CompleteSpace (Matrix (Fin 2) (Fin 2) ℂ) := FiniteDimensional.completeSpace ℂ _
  intro hz
  have h := norm_le_of_mem_pseudospectrum one_power_bound (by norm_num : (0 : ℝ) < 1 / 2) hz
  norm_num [Complex.norm_natCast] at h
