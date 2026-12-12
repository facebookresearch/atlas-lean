/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.KacMurdockSzego
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix Polynomial

-- A negative parameter outside the correlation regime. The endpoint and interior
-- diagonals differ, the signs of the off-diagonals matter, and the determinant is negative.
example :
    let K := kacMurdockSzego 4 (-2 : ℝ)
    MetaMathlibExt.IsSymmetricToeplitzMatrix K ∧ K 0 3 = -8 ∧ K.det = -27 ∧
      K⁻¹ = (-1 / 3 : ℝ) • !![1, 2, 0, 0; 2, 5, 2, 0; 0, 2, 5, 2; 0, 0, 2, 1] ∧
      K.charpoly.roots.Nodup ∧ K.charpoly.roots.card = 4 := by
  intro K
  refine ⟨isSymmetricToeplitzMatrix_kacMurdockSzego 3 _, ?_, ?_, ?_,
    simple_spectrum_kacMurdockSzego 2 _ (by norm_num) (by norm_num) (by norm_num)⟩
  · norm_num [K, kacMurdockSzego, Nat.dist]
  · simpa only [K, det_kacMurdockSzego] using (by norm_num : (1 - (-2 : ℝ) ^ 2) ^ 3 = -27)
  · rw [show K⁻¹ = _ from inv_kacMurdockSzego 2 (-2 : ℝ) (by norm_num) (by norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.smul_apply, Nat.dist]

-- For r = 0 the determinant and inverse formulas still hold, but the eigenvalue 1 repeats.
example :
    let K := kacMurdockSzego 2 (0 : ℝ)
    K⁻¹ = 1 ∧ K.charpoly.roots = ({1, 1} : Multiset ℝ) := by
  intro K
  have eq : K = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [K, kacMurdockSzego, Nat.dist, one_apply]
  rw [eq, inv_one, charpoly_one, roots_pow, ← C_1 (R := ℝ), roots_X_sub_C]
  simp [two_nsmul]

-- Both singular limits remain covered by the determinant statement.
example (n : ℕ) : (kacMurdockSzego (n + 2) (1 : ℝ)).det = 0 ∧
    (kacMurdockSzego (n + 2) (-1 : ℝ)).det = 0 := by
  rw [det_kacMurdockSzego (n + 1), det_kacMurdockSzego (n + 1)]; simp
