/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.QuantumInformation.Finite.ExponentialGroupCommutator
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Checks for the sign, matrix order, and scaling of the commutator approximation -/

open Matrix NormedSpace MathlibExt.QuantumInformation.Finite
open scoped Matrix.Norms.L2Operator

namespace MathlibExtTest.QuantumInformation.Finite.GroupCommutator

private abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℂ
private def X : Mat₂ := !![0, 1; 1, 0]
private def Z : Mat₂ := !![1, 0; 0, -1]
private def J : Mat₂ := !![0, 2; -2, 0]

-- The leading Lie bracket of iX and iZ is -(XZ-ZX), not XZ-ZX.
private lemma signed_bracket : -(X * Z - Z * X) = J := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [X, Z, J, Matrix.mul_apply, Fin.sum_univ_two]

example : (-(X * Z - Z * X)) 0 1 = 2 ∧ (X * Z - Z * X) 0 1 = -2 := by
  rw [signed_bracket]
  norm_num [X, Z, J, Matrix.mul_apply, Fin.sum_univ_two]

-- Scaling two *noncommuting* Hermitian factors by s scales the target bracket by s².
example : ∃ C : ℝ, 0 < C ∧ ∀ s δ : ℝ, ‖(s : ℂ) • X‖ < δ → ‖(s : ℂ) • Z‖ < δ → δ ≤ 1 →
    ‖exp (Complex.I • ((s : ℂ) • X)) * exp (Complex.I • ((s : ℂ) • Z)) *
      exp (-(Complex.I • ((s : ℂ) • X))) * exp (-(Complex.I • ((s : ℂ) • Z))) -
      exp ((s ^ 2 : ℂ) • J)‖ ≤ C * δ ^ 3 := by
  obtain ⟨C, hC, hall⟩ := exists_cubic_exponential_commutator_bound
  refine ⟨C, hC, fun s δ hx hz hδ ↦ ?_⟩
  have hX : ((s : ℂ) • X).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, Matrix.conjTranspose_apply]
  have hZ : ((s : ℂ) • Z).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Z, Matrix.conjTranspose_apply]
  have h := hall 2 _ _ hX hZ δ hx hz hδ
  have he : -(((s : ℂ) • X) * ((s : ℂ) • Z) - ((s : ℂ) • Z) * ((s : ℂ) • X)) =
      (s ^ 2 : ℂ) • J := by
    rw [← signed_bracket]
    simp [smul_smul, smul_sub, pow_two, ← Complex.ofReal_mul]
  rwa [he] at h

#print axioms MathlibExt.QuantumInformation.Finite.exists_cubic_exponential_commutator_bound

end MathlibExtTest.QuantumInformation.Finite.GroupCommutator
