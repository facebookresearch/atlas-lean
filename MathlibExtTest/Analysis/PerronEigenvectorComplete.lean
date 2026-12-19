/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PerronEigenvectorComplete
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace MathlibExt.Analysis.PerronEigenvectorCompleteTest

open WantedExt.Analysis.PerronEigenvectorWanted
open MathlibExt.LinearAlgebra.Matrix.PerronFrobeniusWanted

private def upperTri : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => match i.1, j.1 with
    | 0, 0 => 2
    | 0, 1 => 1
    | 1, 0 => 0
    | _, _ => 3

private def rot90 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => match i.1, j.1 with
    | 0, 1 => -1
    | 1, 0 => 1
    | _, _ => 0

/-- Positive test on a reducible (upper-triangular) nonnegative `2 × 2` matrix. -/
example :
    ∃ u : Fin 2 → ℝ, u ≠ 0 ∧ (∀ i, 0 ≤ u i) ∧
      upperTri.mulVec u = (spectralRadius ℂ (toComplexMatrix upperTri)).toReal • u := by
  refine perron_eigenvector_nonneg upperTri fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [upperTri]

/-- Positive test on the `2 × 2` zero matrix (boundary case with spectral radius `0`). -/
example :
    ∃ u : Fin 2 → ℝ, u ≠ 0 ∧ (∀ i, 0 ≤ u i) ∧
      (0 : Matrix (Fin 2) (Fin 2) ℝ).mulVec u =
        (spectralRadius ℂ (toComplexMatrix (0 : Matrix (Fin 2) (Fin 2) ℝ))).toReal • u :=
  perron_eigenvector_nonneg 0 fun _ _ => le_rfl

/-- Negative boundary test: dropping nonnegativity (`hB`) makes the conclusion false—the
`90°` rotation matrix `rot90` has no real eigenvector at all. -/
example :
    ¬ ∃ u : Fin 2 → ℝ, u ≠ 0 ∧ (∀ i, 0 ≤ u i) ∧
      rot90.mulVec u = (spectralRadius ℂ (toComplexMatrix rot90)).toReal • u := by
  rintro ⟨u, hu_ne, -, hmul⟩
  set ρ := (spectralRadius ℂ (toComplexMatrix rot90)).toReal
  have h0 : -u 1 = ρ * u 0 := by
    have := congr_fun hmul 0
    simpa [rot90, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have h1 : u 0 = ρ * u 1 := by
    have := congr_fun hmul 1
    simpa [rot90, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hsq : (ρ ^ 2 + 1) * u 1 = 0 := by
    have : ρ * (ρ * u 1) = -u 1 := by rw [← h1, h0]
    nlinarith
  have hpos : (0 : ℝ) < ρ ^ 2 + 1 := by positivity
  have hu1 : u 1 = 0 := (mul_eq_zero.mp hsq).resolve_left hpos.ne'
  have hu0 : u 0 = 0 := by rw [h1, hu1, mul_zero]
  apply hu_ne
  funext i
  fin_cases i
  · exact hu0
  · exact hu1

end MathlibExt.Analysis.PerronEigenvectorCompleteTest
