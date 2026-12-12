/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.FuchsCavesMeasurement
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix PhyslibExt.QuantumInfo.FuchsCaves MathlibExt.Quantum.ClassicalFuchsVanDeGraaf
open scoped Matrix RealInnerProductSpace

namespace PhyslibExtTest.QuantumInfo.FuchsCavesMeasurement

private abbrev D := Fin 3

/-- A real superposition with rational amplitudes. -/
private noncomputable def ψ : Ket D :=
  ⟨![3 / 5, 4 / 5, 0], by norm_num [Fin.sum_univ_three, norm_div]⟩

private noncomputable abbrev ρ := MState.pure (Ket.basis (0 : D))
private noncomputable abbrev σ := MState.pure ψ

private lemma diag_ρ : ρ.M = HermitianMat.diagonal ℂ ![1, 0, 0] := by
  ext1; ext i j
  change ρ.m i j = (Matrix.diagonal (fun k : D ↦ ((![1, 0, 0] k : ℝ) : ℂ))) i j
  fin_cases i <;> fin_cases j <;>
    norm_num [MState.pure_apply, ρ, Ket.basis, Ket.apply, diagonal_apply]

private lemma sqrt_ρ : ρ.M.sqrt = ρ.M := by
  rw [diag_ρ, HermitianMat.sqrt, HermitianMat.cfc_diagonal]; congr 1
  funext i; fin_cases i <;> norm_num

private lemma compressed : σ.M.conj ρ.M.sqrt.mat = HermitianMat.diagonal ℂ ![9 / 25, 0, 0] := by
  rw [sqrt_ρ, diag_ρ]; ext1; ext i j
  change ((Matrix.diagonal (fun k : D ↦ ((![1, 0, 0] k : ℝ) : ℂ))) * σ.m *
    (Matrix.diagonal (fun k : D ↦ ((![1, 0, 0] k : ℝ) : ℂ)))ᴴ) i j =
    (Matrix.diagonal (fun k : D ↦ ((![9 / 25, 0, 0] k : ℝ) : ℂ))) i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
    Matrix.diagonal_mul, σ, ψ, MState.pure_apply, Ket.apply, Matrix.diagonal_apply]
  have conj_nat (n : ℕ) : (starRingEnd ℂ) (n : ℂ) = (n : ℂ) := map_natCast _ n
  norm_num [show (starRingEnd ℂ) 3 = 3 from conj_nat 3,
    show (starRingEnd ℂ) 5 = 5 from conj_nat 5]


private lemma fidelity_value : ρ.fidelity σ = 3 / 5 := by
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h25 : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [MState.fidelity, compressed, HermitianMat.sqrt, HermitianMat.cfc_diagonal,
    HermitianMat.trace_diagonal, Fin.sum_univ_three]; norm_num [Real.sqrt_div, h9, h25]

-- The states are not simultaneously diagonal: the (0,1) commutator entry is nonzero.
example : (ρ.m * σ.m) 0 1 ≠ (σ.m * ρ.m) 0 1 := by
  norm_num [Matrix.mul_apply, Fin.sum_univ_three, σ, ρ, MState.pure_apply, Ket.apply, Ket.basis, ψ]

-- Both inputs have rank one and a two-dimensional kernel. Every POVM has overlap at least 3/5,
-- and this number, not its square 9/25, is attained by a three-element basis measurement.
example {X : Type*} [Fintype X] (L : POVM X D) :
    3 / 5 ≤ bhattacharyyaCoeff (fun i ↦ (L.measure ρ i : ℝ)) (fun i ↦ (L.measure σ i : ℝ)) ∧
      ∃ U : unitaryGroup D ℂ, bhattacharyyaCoeff (fun i ↦ ((basisMeasurement U).measure ρ i : ℝ))
        (fun i ↦ ((basisMeasurement U).measure σ i : ℝ)) = 3 / 5 := by
  simpa only [fidelity_value] using
    And.intro (fidelity_le_measurementOverlap ρ σ L) (exists_basisMeasurement_eq_fidelity ρ σ)

/-- The single-outcome measurement reveals no information. -/
private noncomputable def trivialMeasurement : POVM Unit D where
  mats _ := 1
  nonneg _ := zero_le_one
  normalized := by simp

example : ρ.fidelity σ < bhattacharyyaCoeff (fun i ↦ (trivialMeasurement.measure ρ i : ℝ))
    (fun i ↦ (trivialMeasurement.measure σ i : ℝ)) := by
  have one (τ : MState D) : (trivialMeasurement.measure τ () : ℝ) = 1 := by
    simpa using (trivialMeasurement.measure τ).normalized
  rw [fidelity_value]; norm_num [bhattacharyyaCoeff, one]

end PhyslibExtTest.QuantumInfo.FuchsCavesMeasurement
