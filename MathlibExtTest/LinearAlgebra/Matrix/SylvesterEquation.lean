/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.SylvesterEquation
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests for the Sylvester and Lyapunov matrix equations.

The real diagonal matrices `diag(1, 2)` and `diag(3, 4)` have disjoint spectra, so `X = 0` is the
only matrix with `diag(1, 2) X = X diag(3, 4)`, and `diag(1, 2) X - X diag(3, 4) = 1` is solvable.
The diagonal matrix `M = diag(1, -2)` has eigenvalues `1` and `-2`, no two of which add up to `0`,
so `Mᵀ P + P M = 1` has a symmetric solution, for instance `P = diag(1/2, -1/4)`; since the
eigenvalue `1` has positive real part, the quadratic form of every such `P` takes a positive value,
and for that `P` it does at the first basis vector. For that `P` and `x = (1, 1)`, both sides of
`xᵀ (Mᵀ P + P M) x = 2 (P x)ᵀ (M x)` are `2`. The square of a matrix intertwines as the matrix
does. -/

@[expose] public section

open Matrix Polynomial

namespace MathlibExtTest.LinearAlgebra.Matrix.SylvesterEquation

-- The spectrum of the complexification of a real diagonal matrix is the set of its diagonal
-- entries.
private theorem spectrum_diagonal_map (d : Fin 2 → ℝ) :
    spectrum ℂ ((diagonal d).map (algebraMap ℝ ℂ)) = Set.range fun i => (d i : ℂ) := by
  rw [diagonal_map (map_zero _), spectrum_diagonal]
  rfl

-- `diag(1, 2)` and `diag(3, 4)` have disjoint spectra.
private theorem disjoint_twelve_threeFour :
    Disjoint (spectrum ℂ ((diagonal ![(1 : ℝ), 2]).map (algebraMap ℝ ℂ)))
      (spectrum ℂ ((diagonal ![(3 : ℝ), 4]).map (algebraMap ℝ ℂ))) := by
  rw [spectrum_diagonal_map, spectrum_diagonal_map, Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  fin_cases i <;> fin_cases j <;> norm_num at hj

-- So `diag(1, 2) X = X diag(3, 4)` forces `X = 0`.
example (X : Matrix (Fin 2) (Fin 2) ℝ)
    (h : diagonal ![(1 : ℝ), 2] * X = X * diagonal ![(3 : ℝ), 4]) : X = 0 :=
  eq_zero_of_mul_eq_mul_of_disjoint disjoint_twelve_threeFour h

-- And the Sylvester equation `diag(1, 2) X - X diag(3, 4) = 1` is solvable.
example : ∃ X : Matrix (Fin 2) (Fin 2) ℝ,
    diagonal ![(1 : ℝ), 2] * X - X * diagonal ![(3 : ℝ), 4] = 1 :=
  exists_mul_sub_mul_eq_of_disjoint disjoint_twelve_threeFour 1

-- The diagonal matrix `diag(1, -2)`.
private noncomputable def M : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -2]

-- No two eigenvalues of `M` add up to `0`.
private theorem M_spectrum_add_ne_zero :
    ∀ μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), ∀ ν ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)),
      μ + ν ≠ 0 := by
  rw [M, spectrum_diagonal_map]
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  fin_cases i <;> fin_cases j <;> norm_num

-- `1` is an eigenvalue of `M`.
private theorem one_mem_spectrum_M : (1 : ℂ) ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) := by
  rw [M, spectrum_diagonal_map]
  exact ⟨0, by simp⟩

-- So `Mᵀ P + P M = 1` has a symmetric solution, and its quadratic form takes a positive value.
example : ∃ P : Matrix (Fin 2) (Fin 2) ℝ, Pᵀ = P ∧ Mᵀ * P + P * M = 1 ∧
    ∃ v : Fin 2 → ℝ, 0 < v ⬝ᵥ (P *ᵥ v) := by
  obtain ⟨P, hP, hMP⟩ := exists_transpose_mul_add_mul_eq M_spectrum_add_ne_zero transpose_one
  exact ⟨P, hP, hMP, exists_dotProduct_mulVec_pos hP hMP one_mem_spectrum_M (by norm_num)⟩

-- For instance `P = diag(1/2, -1/4)`, which is indefinite.
example : (diagonal ![(1 / 2 : ℝ), -1 / 4])ᵀ = diagonal ![(1 / 2 : ℝ), -1 / 4] ∧
    Mᵀ * diagonal ![(1 / 2 : ℝ), -1 / 4] + diagonal ![(1 / 2 : ℝ), -1 / 4] * M = 1 ∧
    0 < Pi.single 0 1 ⬝ᵥ (diagonal ![(1 / 2 : ℝ), -1 / 4] *ᵥ Pi.single 0 1) ∧
    Pi.single 1 1 ⬝ᵥ (diagonal ![(1 / 2 : ℝ), -1 / 4] *ᵥ Pi.single 1 1) < 0 := by
  refine ⟨diagonal_transpose _, ?_, ?_, ?_⟩
  · rw [M, diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_add,
      ← diagonal_one]
    congr 1
    funext i
    fin_cases i <;> norm_num
  · norm_num [dotProduct, mulVec, diagonal, Fin.sum_univ_two]
  · norm_num [dotProduct, mulVec, diagonal, Fin.sum_univ_two]

-- `xᵀ (Mᵀ P + P M) x = 2 (P x)ᵀ (M x)` for symmetric `P`: for `P = diag(1/2, -1/4)` and
-- `x = (1, 1)`, the right side is `2 ((1/2) · 1 + (-1/4) · (-2)) = 2`.
example : (![1, 1] : Fin 2 → ℝ) ⬝ᵥ
    ((Mᵀ * diagonal ![(1 / 2 : ℝ), -1 / 4] + diagonal ![(1 / 2 : ℝ), -1 / 4] * M) *ᵥ ![1, 1]) =
      2 := by
  rw [dotProduct_transpose_mul_add_mul_mulVec (diagonal_transpose _)]
  norm_num [M, dotProduct, mulVec, diagonal, Fin.sum_univ_two]

-- Intertwining passes to polynomials: `B X = X C` gives `B² X = X C²`.
example (B C Y : Matrix (Fin 2) (Fin 2) ℝ) (h : B * Y = Y * C) : B ^ 2 * Y = Y * C ^ 2 := by
  have h2 := aeval_mul_eq_mul_aeval h (X ^ 2 : ℝ[X])
  rwa [map_pow, map_pow, aeval_X, aeval_X] at h2

end MathlibExtTest.LinearAlgebra.Matrix.SylvesterEquation
