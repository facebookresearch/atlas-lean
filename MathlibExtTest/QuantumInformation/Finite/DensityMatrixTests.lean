/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.QuantumInformation.Finite.DensityMatrix

/-! # Tests for density matrices, pure states and reduced states -/

namespace MathlibExtTest.QuantumInformation.Finite.DensityMatrixTests

open Matrix MathlibExt.LinearAlgebra.Matrix.PartialTrace

open scoped ComplexOrder

-- The basis vector `|0⟩` of a qubit is a unit vector, so `|0⟩⟨0|` is a density matrix.
example : (vecMulVec (Pi.single 0 1 : Fin 2 → ℂ) (star (Pi.single 0 1))).IsDensityMatrix :=
  isDensityMatrix_vecMulVec_star (by simp [dotProduct, Fin.sum_univ_two])

-- The sign `-1` has norm one and leaves every pure state unchanged.
example (ψ : Fin 3 → ℂ) :
    vecMulVec ((-1 : ℂ) • ψ) (star ((-1 : ℂ) • ψ)) = vecMulVec ψ (star ψ) :=
  vecMulVec_smul_star_smul (by simp) ψ

-- Normalizing the identity gives the completely mixed qubit state.
example :
    (((1 : Matrix (Fin 2) (Fin 2) ℂ).trace)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsDensityMatrix :=
  isDensityMatrix_inv_trace_smul PosSemidef.one one_ne_zero

-- On the empty index type no matrix has trace one, so there is no density matrix.
example (ρ : Matrix (Fin 0) (Fin 0) ℂ) : ¬ ρ.IsDensityMatrix := fun h ↦ by
  simpa [Matrix.trace] using h.2

-- Both reduced states of a density matrix on a product are density matrices.
example {ρ : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ} (hρ : ρ.IsDensityMatrix) :
    (partialTraceLeft ρ).IsDensityMatrix ∧ (partialTraceRight ρ).IsDensityMatrix :=
  ⟨hρ.partialTraceLeft, hρ.partialTraceRight⟩

-- A qubit-to-qutrit isometry, a rectangular `V` with `Vᴴ * V = 1`, keeps density matrices.
example {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.IsDensityMatrix) {V : Matrix (Fin 3) (Fin 2) ℂ}
    (hV : Vᴴ * V = 1) : (V * ρ * Vᴴ).IsDensityMatrix :=
  hρ.mul_mul_conjTranspose hV

end MathlibExtTest.QuantumInformation.Finite.DensityMatrixTests
