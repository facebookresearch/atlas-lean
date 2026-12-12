/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.AndoNumericalRadius
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Matrix.PosDef

open Matrix MathlibExt.Analysis.InnerProductSpace.NumericalRadius
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace MathlibExtTest.Analysis.Matrix.AndoNumericalRadius

private abbrev N : Matrix (Fin 2) (Fin 2) ℂ := !![0, 2; 0, 0]
private abbrev H : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, -1]

-- The nonnormal doubled shift has radius exactly one, and its completion is singular.
example : numericalRadius (toEuclideanCLM (𝕜 := ℂ) N) = 1 := by
  let v : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim ![1, 0] ![0, 1]
  have eq : fromBlocks (1 + H) N Nᴴ (1 - H) = (2 : ℝ) • vecMulVec v (star v) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      norm_num [v, H, N, diagonal_apply, Matrix.one_apply, conjTranspose_apply, vecMulVec_apply,
        RCLike.real_smul_eq_coe_smul (K := ℂ), map_ofNat]
  have pos := (posSemidef_vecMulVec_self_star v).smul (by norm_num : (0 : ℝ) ≤ 2)
  have upper := (numericalRadius_le_one_iff_posSemidef_block N).mpr ⟨H, by
    rw [IsHermitian, diagonal_conjTranspose]; congr 1; ext i; fin_cases i <;> simp, eq ▸ pos⟩
  have h := norm_le_two_mul_numericalRadius (toEuclideanCLM (𝕜 := ℂ) N)
  let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hx : ‖x‖ = 1 := by
    have e : ‖x‖ ^ 2 = 1 := calc
      _ = ∑ i, ‖x i‖ ^ 2 := EuclideanSpace.norm_sq_eq x
      _ = 1 := by norm_num [x, Fin.sum_univ_two]
    nlinarith [norm_nonneg x]
  have hy : ‖toEuclideanCLM (𝕜 := ℂ) N x‖ = 2 := by
    let y := toEuclideanCLM (𝕜 := ℂ) N x
    have e : ‖y‖ ^ 2 = 4 := calc
      _ = ∑ i, ‖y i‖ ^ 2 := EuclideanSpace.norm_sq_eq y
      _ = 4 := by norm_num [y, x, toEuclideanCLM_toLp, N, mulVec, dotProduct, Fin.sum_univ_two]
    change ‖y‖ = 2; nlinarith [norm_nonneg y]
  have lower := (toEuclideanCLM (𝕜 := ℂ) N).le_opNorm x
  rw [hx, hy, mul_one] at lower; exact le_antisymm upper (by linarith)

-- No choice of Hermitian diagonal correction works for twice the identity.
example : let A := (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    ¬ ∃ H : Matrix (Fin 1) (Fin 1) ℂ, H.IsHermitian ∧
      (fromBlocks (1 + H) A Aᴴ (1 - H)).PosSemidef := by
  intro A h
  have b := (numericalRadius_le_one_iff_posSemidef_block A).mpr h
  have sa : IsSelfAdjoint (toEuclideanCLM (𝕜 := ℂ) A) := by simp [A, IsSelfAdjoint, map_smul]
  rw [numericalRadius_eq_norm_of_isSelfAdjoint sa, l2_opNorm_toEuclideanCLM] at b
  norm_num [A, norm_smul] at b

end MathlibExtTest.Analysis.Matrix.AndoNumericalRadius
