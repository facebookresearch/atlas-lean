/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SimpleZeroPartialIsometry
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Polynomial.RingDivision

open Matrix Polynomial

namespace MathlibExtTest.LinearAlgebra.Matrix.SimpleZeroPartialIsometry

private abbrev M₂ := Matrix (Fin 2) (Fin 2) ℂ
private abbrev tri (a b : ℂ) : M₂ := !![0, a; 0, b]

private lemma cp (a b : ℂ) : (tri a b).charpoly = X * (X - C b) := by
  simp [charpoly, charmatrix, det_fin_two, tri, Matrix.scalar_apply]

-- A nonnormal partial isometry and its off-diagonal sign change; the nonzero root is interior.
example : ∃ W : unitaryGroup (Fin 2) ℂ,
    W.val * tri (3 / 5) (4 / 5) * W.valᴴ = tri (-(3 / 5)) (4 / 5) := by
  have iso (a : ℂ) (h : a = 3 / 5 ∨ a = -(3 / 5)) :
      tri a (4 / 5) * (tri a (4 / 5))ᴴ * tri a (4 / 5) = tri a (4 / 5) := by
    rcases h with rfl | rfl <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [tri, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two, conjTranspose_apply,
        map_ofNat]
  have simple (a : ℂ) : (tri a (4 / 5)).charpoly.rootMultiplicity 0 = 1 := by
    rw [cp, rootMultiplicity_mul (mul_ne_zero X_ne_zero (X_sub_C_ne_zero _)),
      rootMultiplicity_eq_zero (p := X - C (4 / 5 : ℂ)) (by norm_num [IsRoot.def]), add_zero]
    simpa using (rootMultiplicity_X_sub_C_self (x := (0 : ℂ)))
  apply (partialIsometry_unitarilySimilar_iff_charpoly _ _ (iso _ (.inl rfl)) (iso _ (.inr rfl))
    (simple _) (simple _)).mpr
  rw [cp, cp]

-- If zero is repeated, the zero matrix and a nonzero nilpotent partial isometry have identical
-- characteristic polynomials but are not unitarily similar.
example : let N := tri 1 0
    N * Nᴴ * N = N ∧ (0 : M₂).charpoly = N.charpoly ∧
      ¬ ∃ W : unitaryGroup (Fin 2) ℂ, W.val * 0 * W.valᴴ = N := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [tri, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two, conjTranspose_apply]
  · simp [cp, pow_two]
  · rintro ⟨W, eq⟩
    have h := congrFun (congrFun eq 0) 1
    simp [tri] at h

end MathlibExtTest.LinearAlgebra.Matrix.SimpleZeroPartialIsometry
