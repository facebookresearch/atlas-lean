/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.AsymmetricSignedConvolution
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace AsymmetricSignedConvolutionTest
open Matrix Matrix.SignedConvolution Finset Equiv Polynomial
open scoped Matrix Polynomial

-- Independent enumeration of the two possible permutations and four possible sign vectors.

private def sample (t : Fin 8) : Perm (Fin 2) × (Fin 2 → Bool) :=
  (if t.val < 4 then Equiv.refl _ else Equiv.swap 0 1,
    fun i ↦ decide (if i = 0 then t.val % 2 = 1 else t.val / 2 % 2 = 1))

private lemma eight : Function.Bijective sample := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨?_, by decide⟩
  intro i j; fin_cases i <;> fin_cases j <;> decide

private def signMatrix (t : Fin 8) : Matrix (Fin 2) (Fin 2) ℤ :=
  of fun i j ↦ if (sample t).1 i = j then (if (sample t).2 i then - 1 else 1) else 0

example (t : Fin 8) : (signMatrix t).map (Int.castRingHom ℝ) =
    signedPermutation (sample t).1 (sample t).2 := by
  ext i j; simp only [signMatrix, signedPermutation, of_apply, map_apply]
  split_ifs <;> simp

private def candidate (p s : Fin 8) : Matrix (Fin 2) (Fin 2) ℤ :=
  diagonal ![1, 2] + signMatrix p * diagonal ![3, 4] * (signMatrix s)ᵀ

-- For 2×2 M the trace of MMᵀ is the sum of the four squared entries; det(MMᵀ)=det(M)².
-- Summing before division by 64 avoids any use of the convolution coefficient formula here.
example : Function.Bijective sample ∧
    (∑ p : Fin 8, ∑ s : Fin 8, ∑ i : Fin 2, ∑ j : Fin 2, (candidate p s i j) ^ 2) = 1920 ∧
    (∑ p : Fin 8, ∑ s : Fin 8, (candidate p s).det ^ 2) = 11472 := by
  refine ⟨eight, ?_, ?_⟩
  · decide
  · simp only [det_fin_two]; decide

-- The theorem at the same data gives the three coefficients 1, −30, and 717/4.
example : let f := meanGramCharpoly ![(1: ℝ), 2] ![(3: ℝ), 4]
    f.coeff 2 = 1 ∧ f.coeff 1 = -30 ∧ f.coeff 0 = 717 / 4 := by
  intro f
  have eq (k : ℕ) (h : k ≤ 2) := meanGramCharpoly_coeff ![(1: ℝ), 2] ![(3: ℝ), 4] h
  have a := eq 0 (by decide); have b := eq 1 (by decide); have c := eq 2 (by decide)
  norm_num [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    diagonal_mul_diagonal, charpoly_diagonal, Fin.prod_univ_succ, sub_mul, mul_sub,
    coeff_sub, coeff_X_pow, coeff_mul_X, coeff_X_mul, f, Nat.factorial] at a b c
  simp only [← Polynomial.C_mul] at a b c
  norm_num [coeff_X, Polynomial.coeff_C] at a b c
  exact ⟨a, b, c⟩

-- The empty matrix has characteristic polynomial 1; zero singular values are allowed.
example (a b : Fin 0 → ℝ) : (meanGramCharpoly a b).coeff 0 = 1 := by
  simpa using meanGramCharpoly_coeff a b (k := 0) (by decide)

end AsymmetricSignedConvolutionTest
