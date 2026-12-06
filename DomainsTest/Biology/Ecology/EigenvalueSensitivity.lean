/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Ecology.EigenvalueSensitivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-! # Tests for eigenvalue sensitivity in matrix population models -/

namespace DomainsTest.Biology.Ecology.EigenvalueSensitivity

open Matrix Polynomial
open WantedExt.Biology.Ecology.EigenvalueSensitivityWanted

private def proj : Fin 2 → Fin 2 → ℝ := Matrix.of.symm (Matrix.diagonal ![2, 1])
private def w0 : Fin 2 → ℝ := ![1, 0]
private def v0 : Fin 2 → ℝ := ![1, 0]

private theorem hproj : Matrix.of proj = Matrix.diagonal ![2, 1] := rfl

private theorem hcharpoly : (Matrix.of proj).charpoly = (X - C 2) * (X - C 1) := by
  rw [hproj, Matrix.charpoly, Matrix.charmatrix_diagonal, Matrix.det_diagonal,
    Fin.prod_univ_two]
  simp

private theorem hsimple : IsSimpleEigenvalue proj 2 := by
  show (Matrix.of proj).charpoly.rootMultiplicity 2 = 1
  rw [hcharpoly]
  have hp0 : (X - C 2) * (X - C (1 : ℝ)) ≠ 0 :=
    mul_ne_zero (monic_X_sub_C _).ne_zero (monic_X_sub_C _).ne_zero
  apply le_antisymm
  · rw [rootMultiplicity_le_iff hp0]
    show ¬(X - C 2) ^ 2 ∣ (X - C 2) * (X - C 1)
    intro hdvd
    rw [pow_two] at hdvd
    have hcancel : (X - C (2 : ℝ)) ∣ (X - C (1 : ℝ)) :=
      (mul_dvd_mul_iff_left (monic_X_sub_C _).ne_zero).mp hdvd
    obtain ⟨q, hq⟩ := hcancel
    have heval := congrArg (Polynomial.eval 2) hq
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at heval
    norm_num at heval
  · rw [le_rootMultiplicity_iff hp0, pow_one]
    exact dvd_mul_right _ _

private theorem hw0 : w0 ≠ 0 := by
  intro h
  have hcon := congrFun h 0
  simp [w0] at hcon

private theorem hv0 : v0 ≠ 0 := by
  intro h
  have hcon := congrFun h 0
  simp [v0] at hcon

private theorem hAw : Matrix.of proj *ᵥ w0 = (2 : ℝ) • w0 := by
  funext i
  fin_cases i <;> norm_num [hproj, Matrix.mulVec_diagonal, Pi.smul_apply,
    smul_eq_mul, w0]

private theorem hvA : v0 ᵥ* Matrix.of proj = (2 : ℝ) • v0 := by
  funext j
  fin_cases j <;> norm_num [hproj, Matrix.vecMul_diagonal, Pi.smul_apply,
    smul_eq_mul, v0]

private theorem hdot : v0 ⬝ᵥ w0 = 1 := by
  norm_num [dotProduct, Fin.sum_univ_two, w0, v0]

/-- The dominant eigenvalue's sensitivities: `∂λ/∂a₀₀ = 1`, `∂λ/∂a₁₁ = 0`. -/
example : v0 ⬝ᵥ w0 ≠ 0 ∧ ∃ Λ : (Fin 2 → Fin 2 → ℝ) → ℝ, Λ proj = 2 ∧ DifferentiableAt ℝ Λ proj ∧
    (Matrix.of proj).charpoly.eval (Λ proj) = 0 ∧
    fderiv ℝ Λ proj (Pi.single 0 (Pi.single 0 1)) = 1 ∧
    fderiv ℝ Λ proj (Pi.single 1 (Pi.single 1 1)) = 0 := by
  obtain ⟨hdot_ne, Λ, hΛa, hdiff, hroot, hderiv⟩ :=
    eigenvalue_sensitivity proj 2 hsimple w0 v0 hw0 hv0 hAw hvA
  have hroot0 : (Matrix.of proj).charpoly.eval (Λ proj) = 0 := by
    have hmem := Filter.Eventually.self_of_nhds hroot
    exact hmem
  refine ⟨hdot_ne, Λ, hΛa, hdiff, hroot0, ?_, ?_⟩
  · rw [hderiv 0 0, hdot]
    norm_num [w0, v0]
  · rw [hderiv 1 1, hdot]
    norm_num [w0, v0]

private def proj2 : Fin 2 → Fin 2 → ℝ := Matrix.of.symm !![0, 2; 1, 1]
private def w2 : Fin 2 → ℝ := ![1, 1]
private def v2 : Fin 2 → ℝ := ![1, 2]

private theorem hproj2 : Matrix.of proj2 = !![0, 2; 1, 1] := rfl

private theorem hcharpoly2 : (Matrix.of proj2).charpoly = (X - C 2) * (X - C (-1)) := by
  rw [hproj2, Matrix.charpoly, Matrix.det_fin_two]
  simp [Polynomial.C_ofNat]
  ring

private theorem hsimple2 : IsSimpleEigenvalue proj2 2 := by
  show (Matrix.of proj2).charpoly.rootMultiplicity 2 = 1
  rw [hcharpoly2]
  have hp0 : (X - C 2) * (X - C (-1 : ℝ)) ≠ 0 :=
    mul_ne_zero (monic_X_sub_C _).ne_zero (monic_X_sub_C _).ne_zero
  apply le_antisymm
  · rw [rootMultiplicity_le_iff hp0]
    show ¬(X - C 2) ^ 2 ∣ (X - C 2) * (X - C (-1))
    intro hdvd
    rw [pow_two] at hdvd
    have hcancel : (X - C (2 : ℝ)) ∣ (X - C (-1 : ℝ)) :=
      (mul_dvd_mul_iff_left (monic_X_sub_C _).ne_zero).mp hdvd
    obtain ⟨q, hq⟩ := hcancel
    have heval := congrArg (Polynomial.eval 2) hq
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at heval
    norm_num at heval
  · rw [le_rootMultiplicity_iff hp0, pow_one]
    exact dvd_mul_right _ _

private theorem hw2 : w2 ≠ 0 := by
  intro h
  have hcon := congrFun h 0
  simp [w2] at hcon

private theorem hv2 : v2 ≠ 0 := by
  intro h
  have hcon := congrFun h 0
  simp [v2] at hcon

private theorem hAw2 : Matrix.of proj2 *ᵥ w2 = (2 : ℝ) • w2 := by
  rw [hproj2]
  funext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Pi.smul_apply, smul_eq_mul, w2]

private theorem hvA2 : v2 ᵥ* Matrix.of proj2 = (2 : ℝ) • v2 := by
  rw [hproj2]
  funext j
  fin_cases j <;> norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    Pi.smul_apply, smul_eq_mul, v2]

private theorem hdot2 : v2 ⬝ᵥ w2 = 3 := by
  norm_num [dotProduct, Fin.sum_univ_two, w2, v2]

/-- Off-diagonal sensitivities distinguish rows from columns: `∂λ/∂a₀₁ = 1 / 3` while
`∂λ/∂a₁₀ = 2 / 3`. -/
example : v2 ⬝ᵥ w2 ≠ 0 ∧ ∃ Λ : (Fin 2 → Fin 2 → ℝ) → ℝ, Λ proj2 = 2 ∧ DifferentiableAt ℝ Λ proj2 ∧
    (Matrix.of proj2).charpoly.eval (Λ proj2) = 0 ∧
    fderiv ℝ Λ proj2 (Pi.single 0 (Pi.single 1 1)) = 1 / 3 ∧
    fderiv ℝ Λ proj2 (Pi.single 1 (Pi.single 0 1)) = 2 / 3 := by
  obtain ⟨hdot_ne, Λ, hΛa, hdiff, hroot, hderiv⟩ :=
    eigenvalue_sensitivity proj2 2 hsimple2 w2 v2 hw2 hv2 hAw2 hvA2
  have hroot0 : (Matrix.of proj2).charpoly.eval (Λ proj2) = 0 := by
    have hmem := Filter.Eventually.self_of_nhds hroot
    exact hmem
  refine ⟨hdot_ne, Λ, hΛa, hdiff, hroot0, ?_, ?_⟩
  · rw [hderiv 0 1, hdot2]
    norm_num [w2, v2]
  · rw [hderiv 1 0, hdot2]
    norm_num [w2, v2]

end DomainsTest.Biology.Ecology.EigenvalueSensitivity
