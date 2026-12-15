/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import MathlibExt.LinearAlgebra.Matrix.LowRankPairing

/-!
# Tests for pairing a matrix with a matrix of low rank

The rank-one matrix `Δ = [[1, 2], [1, 2]]` factors as `M Rᵀ` with `M = [[1], [1]]` and
`R = [[1], [2]]`, of one column, so `⟨E, Δ⟩_F ≤ √T ‖Δ‖_F` whenever `‖Eᵀ u‖² ≤ T ‖u‖²` for every
`u`; for the identity matrix (`T = 1`) this reads `3 ≤ √10`.
-/

@[expose] public section

open Matrix MathlibExt.LinearAlgebra.Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.LowRankPairing

/-- The rank-one matrix `[[1, 2], [1, 2]]` as `M Rᵀ` with one column. -/
theorem factorization :
    (!![1, 2; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ) =
      (!![1; 1] : Matrix (Fin 2) (Fin 1) ℝ) * (!![1; 2] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- The pairing bound for the explicit rank-one factorization. -/
example (E : Matrix (Fin 2) (Fin 2) ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hE : ∀ u : Fin 2 → ℝ, ∑ j, (∑ i, u i * E i j) ^ 2 ≤ T * ∑ i, u i ^ 2) :
    ∑ i, ∑ j, E i j * (!![1, 2; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ) i j ≤
      √(((1 : ℕ) : ℝ) * T) * √(∑ i, ∑ j, (!![1, 2; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ) i j ^ 2) :=
  sum_mul_le_of_eq_mul_transpose E _ _ _ factorization hT hE

/-- For the identity matrix, `T = 1` works, and the bound reads `3 ≤ √10`. -/
example :
    ∑ i, ∑ j, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j * (!![1, 2; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ) i j ≤
      √(((1 : ℕ) : ℝ) * 1) * √(∑ i, ∑ j, (!![1, 2; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ) i j ^ 2) :=
  sum_mul_le_of_eq_mul_transpose 1 _ _ _ factorization zero_le_one fun u => by
    simp [Fin.sum_univ_two, Matrix.one_apply]

end MathlibExtTest.LinearAlgebra.Matrix.LowRankPairing
