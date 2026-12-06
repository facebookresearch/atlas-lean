/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PositivePerron
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the nonnegative eigenvectors of a positive matrix

The `2 × 2` matrix `J` of ones has the eigenvector `(1, 1)` with eigenvalue `2`.

* `J` is irreducible and support-irreducible.
* The eigenvector `(3, 3)` has the eigenvalue `2` and is `3 (1, 1)`.
* Negative witness: the eigenvector `(1, -1)`, which has a negative entry, has the eigenvalue `0`.
* Every complex eigenvalue of `J` has modulus at most `2`.
-/

open _root_.Matrix MetaMathlibExt.Matrix
open scoped _root_.Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.PositivePerron

/-- The `2 × 2` matrix of ones. -/
def J : _root_.Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.of fun _ _ => 1

theorem J_pos : ∀ i j, 0 < J i j := fun _ _ => by simp [J]

theorem J_mulVec (a b : ℝ) : J *ᵥ ![a, b] = ![a + b, a + b] := by
  funext i
  fin_cases i <;> simp [J, mulVec, dotProduct, Fin.sum_univ_two]

theorem perron : J *ᵥ ![1, 1] = (2 : ℝ) • ![1, 1] := by
  rw [J_mulVec]
  funext i
  fin_cases i <;> simp <;> norm_num

example : J.IsIrreducible ∧ IsSupportIrreducible J :=
  ⟨isIrreducible_of_pos J_pos, isSupportIrreducible_of_pos J_pos⟩

example (μ : ℝ) (h : J *ᵥ ![3, 3] = μ • ![3, 3]) :
    μ = 2 ∧ ∃ c : ℝ, 0 < c ∧ ![3, 3] = c • (![1, 1] : Fin 2 → ℝ) :=
  eigenvalue_eq_and_exists_pos_smul_of_pos J_pos (fun i => by fin_cases i <;> simp) perron
    (fun i => by fin_cases i <;> simp) (fun h0 => by simpa using congrFun h0 0) h

-- Negative witness: without nonnegativity the eigenvalue may differ from `2`.
example : J *ᵥ ![1, -1] = (0 : ℝ) • ![1, -1] := by
  rw [J_mulVec]
  funext i
  fin_cases i <;> simp

example : ∀ μ ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)), ‖μ‖ ≤ 2 :=
  (pos_and_norm_le_of_mem_spectrum_of_pos J_pos (fun i => by fin_cases i <;> simp) perron).2

end MathlibExtTest.LinearAlgebra.Matrix.PositivePerron
