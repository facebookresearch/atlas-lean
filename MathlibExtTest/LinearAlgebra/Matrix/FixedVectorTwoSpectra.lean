/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.FixedVectorTwoSpectra
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix Polynomial

namespace MathlibExtTest.LinearAlgebra.Matrix.FixedVectorTwoSpectra

-- No cyclicity or nonzero-vector assumption: at zero the two tests coincide.
example {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (ha : A.IsSymm) (hb : B.IsSymm)
    (h : A.charpoly = B.charpoly) : ∃ Q : orthogonalGroup (Fin n) ℝ, B = Q.val * A * Q.valᵀ := by
  obtain ⟨Q, _, he⟩ := (ha.exists_orthogonal_fixing_iff_charpoly_rankOne hb 0).mpr
    ⟨h, by simpa using h⟩
  exact ⟨Q, he⟩

private def firstVec (n : ℕ) : Fin (n+1) → ℝ := Pi.single 0 1

private theorem first_outer (n : ℕ) :
    vecMulVec (firstVec n) (firstVec n) = diagonal (firstVec n) := by
  apply Matrix.ext; intro i j; by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp_all [firstVec, vecMulVec_apply, diagonal_apply]
  omega

-- A repeated eigenvalue and an eigenspace orthogonal to the marked vector: the simple
-- eigenvalue 3 is invisible to the update, but the two characteristic polynomials suffice.
example : let A := diagonal (![0, 0, 3] : Fin 3 → ℝ)
    let B := diagonal (![0, 3, 0] : Fin 3 → ℝ)
    ∃ Q : orthogonalGroup (Fin 3) ℝ, Q.val *ᵥ firstVec 2 = firstVec 2 ∧ B = Q.val * A * Q.valᵀ := by
  intro A B
  apply ((show A.IsSymm from isSymm_diagonal _).exists_orthogonal_fixing_iff_charpoly_rankOne
    (show B.IsSymm from isSymm_diagonal _) _).mpr
  constructor
  · simp [A, B, charpoly_diagonal, Fin.prod_univ_succ, mul_comm]
  · rw [first_outer]; dsimp only [A, B]; rw [diagonal_add, diagonal_add]
    simp [charpoly_diagonal, Fin.prod_univ_succ, firstVec, Pi.single_apply, mul_comm, mul_left_comm]

-- One spectrum alone is insufficient. Switching 0 and 1 between the two coordinate lines
-- preserves the spectrum, but updating the first coordinate gives spectra {1,1} and {2,0}.
example : let A := diagonal (![0, 1] : Fin 2 → ℝ)
    let B := diagonal (![1, 0] : Fin 2 → ℝ)
    A.charpoly = B.charpoly ∧ ¬ ∃ Q : orthogonalGroup (Fin 2) ℝ,
      Q.val *ᵥ firstVec 1 = firstVec 1 ∧ B = Q.val * A * Q.valᵀ := by
  intro A B
  refine ⟨by simp [A,B,charpoly_diagonal,Fin.prod_univ_succ,mul_comm], ?_⟩
  intro he
  have ha : A.IsSymm := isSymm_diagonal _
  obtain ⟨_, hu⟩ := (ha.exists_orthogonal_fixing_iff_charpoly_rankOne
    (show B.IsSymm from isSymm_diagonal _) _).mp he
  rw [first_outer] at hu; dsimp only [A,B] at hu; rw [diagonal_add, diagonal_add] at hu
  have hz := congrArg (Polynomial.eval (0 : ℝ)) hu
  norm_num [charpoly_diagonal, Fin.prod_univ_succ, firstVec, Pi.single_apply] at hz

end MathlibExtTest.LinearAlgebra.Matrix.FixedVectorTwoSpectra
