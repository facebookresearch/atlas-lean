/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SimultaneousUnitaryHollow
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Three traceless Hermitian matrices with no common hollow basis

The literals below are the underlying matrices of the pinned `Qubit.X`, `Qubit.Y`
and `Qubit.Z` (`QuantumInfo.States.Pure.Qubit`). Local notation keeps the statements
applicable to those gates by definitional equality, without importing quantum gates.
-/

namespace HollowPauli

open Matrix
open scoped ComplexConjugate Matrix

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "X" => (!![0, 1; 1, 0] : M₂)
local notation "Y" => (!![0, -Complex.I; Complex.I, 0] : M₂)
local notation "Z" => (!![1, 0; 0, -1] : M₂)

/-- All three observables are Hermitian. -/
theorem hermitian : Matrix.IsHermitian X ∧ Matrix.IsHermitian Y ∧ Matrix.IsHermitian Z := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Matrix.ext <;> intro i j <;>
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

/-- All three observables have trace zero. -/
theorem traces : Matrix.trace X = 0 ∧ Matrix.trace Y = 0 ∧ Matrix.trace Z = 0 := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-- If the `X` and `Y` expectations vanish, so does the off-diagonal product. -/
theorem cross_eq_zero {z : Fin 2 → ℂ}
    (hx : star z ⬝ᵥ (X *ᵥ z) = 0) (hy : star z ⬝ᵥ (Y *ᵥ z) = 0) :
    conj (z 0) * z 1 = 0 := by
  simp [mulVec, dotProduct, Fin.sum_univ_two] at hx hy
  have h : (conj (z 0) * z 1 - conj (z 1) * z 0) * Complex.I = 0 := by
    linear_combination -hy
  have hd := (mul_eq_zero.mp h).resolve_right Complex.I_ne_zero
  linear_combination (hx + hd) / 2

/-- A zero `Z` expectation says that the two squared magnitudes agree. -/
theorem normSq_eq {z : Fin 2 → ℂ} (hz : star z ⬝ᵥ (Z *ᵥ z) = 0) :
    Complex.normSq (z 0) = Complex.normSq (z 1) := by
  apply Complex.ofReal_injective
  rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
  simp [mulVec, dotProduct, Fin.sum_univ_two] at hz
  linear_combination hz

/-- The only common null vector of the three quadratic forms is zero. -/
theorem eq_zero_of_null {z : Fin 2 → ℂ}
    (hx : star z ⬝ᵥ (X *ᵥ z) = 0) (hy : star z ⬝ᵥ (Y *ᵥ z) = 0)
    (hz : star z ⬝ᵥ (Z *ᵥ z) = 0) : z = 0 := by
  have he := normSq_eq hz
  have hh : z 0 = 0 ∨ z 1 = 0 := by simpa using mul_eq_zero.mp (cross_eq_zero hx hy)
  have hb : z 0 = 0 ∧ z 1 = 0 := by
    rcases hh with h | h
    · exact ⟨h, Complex.normSq_eq_zero.mp (by simpa [h] using he.symm)⟩
    · exact ⟨Complex.normSq_eq_zero.mp (by simpa [h] using he), h⟩
  funext i
  fin_cases i
  · exact hb.1
  · exact hb.2

/-- No normalized column vector has all three Pauli expectations zero. -/
theorem no_shared_null_unit_vector : ¬ ∃ z : Fin 2 → ℂ, star z ⬝ᵥ z = 1 ∧
    star z ⬝ᵥ (X *ᵥ z) = 0 ∧ star z ⬝ᵥ (Y *ᵥ z) = 0 ∧ star z ⬝ᵥ (Z *ᵥ z) = 0 := by
  rintro ⟨z, hu, hx, hy, hz⟩
  rw [eq_zero_of_null hx hy hz] at hu
  simp at hu

/-- There is no common unitary change of basis giving three zero diagonals. -/
theorem no_common_unitary : ¬ ∃ U : Matrix.unitaryGroup (Fin 2) ℂ, ∀ i : Fin 2,
    ((U : M₂)ᴴ * X * (U : M₂)) i i = 0 ∧
    ((U : M₂)ᴴ * Y * (U : M₂)) i i = 0 ∧
    ((U : M₂)ᴴ * Z * (U : M₂)) i i = 0 := by
  rintro ⟨U, h⟩
  let z : Fin 2 → ℂ := fun j => U j 0
  have hn : star z ⬝ᵥ z = 1 := by
    have hU : (U : M₂)ᴴ * (U : M₂) = 1 := U.property.1
    simpa [z, Matrix.mul_apply, dotProduct, Matrix.conjTranspose_apply] using
      congrArg (fun A : M₂ => A 0 0) hU
  have hdiag (A : M₂) : ((U : M₂)ᴴ * A * (U : M₂)) 0 0 = star z ⬝ᵥ (A *ᵥ z) := by
    rw [Matrix.mul_assoc]
    rfl
  obtain ⟨hx, hy, hz⟩ := h 0
  exact no_shared_null_unit_vector ⟨z, hn, (hdiag X).symm.trans hx,
    (hdiag Y).symm.trans hy, (hdiag Z).symm.trans hz⟩

-- A pair of noncommuting Pauli matrices does have a common hollow basis.
example : ∃ U : Matrix.unitaryGroup (Fin 2) ℂ, ∀ i,
    (U.valᴴ * X * U.val) i i = 0 ∧ (U.valᴴ * Z * U.val) i i = 0 :=
  Matrix.exists_unitary_simultaneously_hollow X Z hermitian.1 hermitian.2.2 traces.1 traces.2.2

end HollowPauli
