/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.OppenheimDeterminant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Two explicit tests for Oppenheim's determinant inequalities

For the first pair the determinant bounds are both strict: `9 < 12 < 15`.
Replacing the second matrix by a rank-one phase Gram matrix gives `0 < 3 = 3`.
Both chains are computed directly, and the general theorem is also instantiated.
-/

open Complex Matrix
open scoped ComplexOrder

namespace OppenheimTests

local notation "A" => (!![(2 : ℂ), I; -I, 2])
local notation "B" => (!![(2 : ℂ), 1; 1, 2])
local notation "S" => (!![(1 : ℂ), I; -I, 1])
local notation "v" => (![(1 : ℂ), I])

private lemma phase_gram : S = vecMulVec (star v) v := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> norm_num [vecMulVec, Complex.star_def]

private lemma phase_psd : PosSemidef S := phase_gram ▸ posSemidef_vecMulVec_star_self v

private lemma pair_psd : PosSemidef A ∧ PosSemidef B := by
  have hA : A = 1 + S := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
  have hB : B = 1 + vecMulVec (star ![(1 : ℂ), 1]) ![1, 1] := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply, vecMulVec]
  rw [hA, hB]
  exact ⟨PosSemidef.one.add phase_psd, PosSemidef.one.add (posSemidef_vecMulVec_star_self _)⟩

example : PosSemidef S ∧ rank S = 1 := by
  refine ⟨phase_psd, le_antisymm ?_ ?_⟩
  · rw [phase_gram]
    exact rank_vecMulVec_le _ _
  · let z : Unit → Fin 2 := fun _ ↦ 0
    have h : submatrix S z z = 1 := by ext i j : 1; cases i; cases j; rfl
    simpa [h, rank_one] using rank_submatrix_le S z z

private lemma strict_hadamard : A ⊙ B = !![(4 : ℂ), I; -I, 4] := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> norm_num [hadamard_apply]

private lemma ordinary_product : A * B = !![(4 : ℂ) + I, 2 + 2 * I; 2 - 2 * I, 4 - I] := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma singular_hadamard : A ⊙ S = !![(2 : ℂ), -1; -1, 2] := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> norm_num [hadamard_apply]

private lemma det_first : det A = 3 := by norm_num [det_fin_two]
private lemma det_second : det B = 3 := by norm_num [det_fin_two]
private lemma det_phase : det S = 0 := by norm_num [det_fin_two]

private lemma det_strict_hadamard : (A ⊙ B).det = 15 := by
  rw [strict_hadamard]
  norm_num [det_fin_two]

private lemma det_ordinary_product : (A * B).det = 9 := by
  rw [ordinary_product, det_fin_two]
  apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im]

private lemma det_singular_hadamard : (A ⊙ S).det = 3 := by
  rw [singular_hadamard]
  norm_num [det_fin_two]

private lemma strict_middle : det A * (∏ j, B j j) = 12 := by
  norm_num [det_first, Fin.prod_univ_two]

example : det A * det B < det A * (∏ j, B j j) ∧
    det A * (∏ j, B j j) < (A ⊙ B).det := by
  rw [strict_middle, det_first, det_second, det_strict_hadamard]
  norm_num [Complex.lt_def]

-- Neither ordinary multiplication nor the diagonal-product bound gives the Hadamard determinant.
example : (A * B).det ≠ (A ⊙ B).det ∧ det A * (∏ j, B j j) ≠ (A ⊙ B).det := by
  rw [det_ordinary_product, strict_middle, det_strict_hadamard]
  norm_num

example : det A * det S < det A * (∏ j, S j j) ∧
    det A * (∏ j, S j j) = (A ⊙ S).det ∧ (A ⊙ S).det = det A := by
  rw [det_first, det_phase, det_singular_hadamard]
  norm_num [Fin.prod_univ_two, Complex.lt_def]

example : (A * B).det ≤ det A * (∏ i, B i i) ∧ det A * (∏ i, B i i) ≤ (A ⊙ B).det :=
  pair_psd.1.oppenheim_det_hadamard pair_psd.2

-- Either factor may be singular. In this order the middle term vanishes.
example : (S * A).det ≤ det S * (∏ i, A i i) ∧ det S * (∏ i, A i i) ≤ (S ⊙ A).det :=
  phase_psd.oppenheim_det_hadamard pair_psd.1

example : (S * A).det = 0 ∧ det S * (∏ i, A i i) = 0 ∧ (S ⊙ A).det = 3 := by
  rw [hadamard_comm S A, det_mul, det_phase, zero_mul, zero_mul, det_singular_hadamard]
  simp

-- In order zero, both determinants and the empty diagonal product are one.
example (M N : Matrix (Fin 0) (Fin 0) ℂ) :
    (M * N).det = 1 ∧ M.det * (∏ i, N i i) = 1 ∧ (M ⊙ N).det = 1 := by simp

end OppenheimTests
