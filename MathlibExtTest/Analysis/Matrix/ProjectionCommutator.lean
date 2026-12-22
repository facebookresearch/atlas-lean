/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.ProjectionCommutator
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix
open scoped Matrix.Norms.L2Operator

namespace MathlibExtTest.Analysis.Matrix.ProjectionCommutator

private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev Realized {n : ℕ} (K : M n) :=
  ∃ P Q : M n, IsStarProjection P ∧ IsStarProjection Q ∧ P * Q - Q * P = K
private abbrev rotation : M 2 := !![0, 1; -1, 0]

private lemma rotation_unitary : rotation ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]; ext i j
  fin_cases i <;> fin_cases j <;> norm_num [rotation, Matrix.mul_apply, Fin.sum_univ_two,
    conjTranspose_apply, Matrix.one_apply]

-- The bound is attained by two projections onto lines at angle π/4.
example : let K := (1 / 2 : ℂ) • rotation
    Realized K ∧ ‖K‖ = 1 / 2 := by
  let P : M 2 := diagonal ![1, 0]
  let Q : M 2 := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]
  have p : IsStarProjection P := by
    apply isStarProjection_iff'.mpr; constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [P, diagonal_mul_diagonal, diagonal_apply, star_eq_conjTranspose,
        conjTranspose_apply]
  have q : IsStarProjection Q := by
    apply isStarProjection_iff'.mpr; constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [Q, Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose, conjTranspose_apply,
        map_ofNat]
  refine ⟨⟨P, Q, p, q, ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [P, Q, rotation, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct,
        diagonal_apply]
  · rw [norm_smul, CStarRing.norm_of_mem_unitary rotation_unitary]; norm_num

-- Doubling that commutator makes it too large, even though it remains skew-Hermitian.
example : ¬ Realized rotation := by
  intro h
  have b := ((exists_isStarProjection_commutator_iff rotation).mp h).2.1
  rw [CStarRing.norm_of_mem_unitary rotation_unitary] at b; norm_num at b

-- Skew-Hermitian, trace zero and within the bound, but the imaginary spectrum is not paired.
-- In odd dimension an invertible matrix cannot be similar to its negative.
example : let K := diagonal (![Complex.I / 4, Complex.I / 4, -Complex.I / 2] : Fin 3 → ℂ)
    Kᴴ = -K ∧ K.trace = 0 ∧ ‖K‖ ≤ 1 / 2 ∧ ¬ Realized K := by
  intro K
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [K]; rw [diagonal_conjTranspose, diagonal_neg]; congr 1; ext i; fin_cases i <;>
      norm_num [RCLike.star_def, map_ofNat, neg_div]
  · rw [trace_diagonal, Fin.sum_univ_succ]; norm_num; ring
  · rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by norm_num)]; intro i
    fin_cases i <;> norm_num [norm_div]
  · intro h
    obtain ⟨U, eq⟩ := ((exists_isStarProjection_commutator_iff K).mp h).2.2
    have det : K.det = (-K).det := by
      rw [← eq, det_mul, det_mul, mul_right_comm, ← det_mul,
        show U.val * U.valᴴ = 1 from mem_unitaryGroup_iff.mp U.prop, det_one, one_mul]
    have nz : K.det ≠ 0 := by simp [K, det_diagonal, Fin.prod_univ_succ]
    rw [det_neg] at det; simp at det; exact nz (by linear_combination det / 2)

end MathlibExtTest.Analysis.Matrix.ProjectionCommutator
