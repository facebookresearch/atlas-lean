/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.FactorWidthTwo
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.FactorWidthTwo

-- A singular scaled triangle with an isolated fourth vertex. The second row is not diagonally
-- dominant: its off-diagonal absolute row sum is three, but its diagonal is two.
private def triangle : Matrix (Fin 4) (Fin 4) ℝ :=
  !![8, 2, 2, 0; 2, 2, 1, 0; 2, 1, 2, 0; 0, 0, 0, 0]

private lemma triangle_symmetric : triangle.IsSymm := by
  apply IsSymm.ext; intro i j; fin_cases i <;> fin_cases j <;> rfl

private lemma comparison_triangle : signedComparison triangle =
    !![(8 : ℝ), -2, -2, 0; -2, 2, -1, 0; -2, -1, 2, 0; 0, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [signedComparison, triangle]

example : (∃ k : ℕ, ∃ v : Fin k → Fin 4 → ℝ, triangle = ∑ j, vecMulVec (v j) (v j) ∧
    ∀ j, ∃ s : Finset (Fin 4), s.card ≤ 2 ∧ ∀ i ∉ s, v j i = 0) ∧
    signedComparison triangle *ᵥ ![1, 2, 2, 0] = 0 := by
  constructor
  · apply (exists_sum_twoSparse_outerProducts_iff triangle triangle_symmetric).mpr
    rw [comparison_triangle]; apply PosSemidef.of_dotProduct_mulVec_nonneg
    · apply isHermitian_iff_isSymm.mpr; apply IsSymm.ext; intro i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro x; simp [dotProduct, mulVec, Fin.sum_univ_succ]
      nlinarith [sq_nonneg (2*x 0 - x 1), sq_nonneg (2*x 0 - x 2), sq_nonneg (x 1 - x 2)]
  · rw [comparison_triangle]; ext i
    fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_succ]

-- Ordinary positive semidefiniteness is insufficient. The all-ones matrix is a single rank-one
-- outer product, but its comparison matrix has a negative quadratic form on the all-ones vector.
private def ones : Matrix (Fin 3) (Fin 3) ℝ := of fun _ _ ↦ 1

example : ones.PosSemidef ∧ ¬ (∃ k : ℕ, ∃ v : Fin k → Fin 3 → ℝ,
    ones = ∑ j, vecMulVec (v j) (v j) ∧
      ∀ j, ∃ s : Finset (Fin 3), s.card ≤ 2 ∧ ∀ i ∉ s, v j i = 0) := by
  constructor
  · convert posSemidef_vecMulVec_self_star (fun _ : Fin 3 ↦ (1 : ℝ)) using 1
    ext; simp [ones, vecMulVec_apply]
  · intro dec
    have p := (exists_sum_twoSparse_outerProducts_iff ones (IsSymm.ext fun _ _ ↦ rfl)).mp dec
    have h := p.dotProduct_mulVec_nonneg (fun _ ↦ (1 : ℝ))
    norm_num [signedComparison, ones, dotProduct, mulVec, Fin.sum_univ_three] at h

end MathlibExtTest.LinearAlgebra.Matrix.FactorWidthTwo
