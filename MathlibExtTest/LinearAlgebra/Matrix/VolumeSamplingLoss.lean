/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.VolumeSamplingLoss
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Full support gives equality; a singular subset can give strict inequality -/

open Matrix Set.powersetCard

namespace SamplingLossTests

private abbrev A : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
private abbrev B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
private abbrev M (C : Matrix (Fin 2) (Fin 1) ℝ) (s : Set.powersetCard (Fin 2) 1) :=
  C.submatrix (ofFinEmbEquiv.symm s) id
private abbrev loss (C : Matrix (Fin 2) (Fin 1) ℝ) (b : Fin 2 → ℝ) (x : Fin 1 → ℝ) :=
  ∑ i, (b i - (C *ᵥ x) i) ^ 2
private noncomputable abbrev mean (C : Matrix (Fin 2) (Fin 1) ℝ) (b : Fin 2 → ℝ) :=
  (∑ s, (M C s).det ^ 2 * loss C b ((M C s)⁻¹ *ᵥ (b ∘ ofFinEmbEquiv.symm s))) /
    (∑ s, (M C s).det ^ 2)

private lemma index (j : Fin 2) (k : Fin 1) : ofFinEmbEquiv.symm (ofSingleton j) k = j := by
  have h := (mem_range_ofFinEmbEquiv_symm_iff_mem (ofSingleton j) _).mp ⟨k, rfl⟩
  exact Finset.mem_singleton.mp h

-- The two possible interpolants have full-data losses 4, while least squares has loss 2.
example : mean A ![0, 2] = 4 ∧ loss A ![0, 2] (A.moorePenrose *ᵥ ![0, 2]) = 2 := by
  let U : Matrix (Fin 1) (Fin 2) ℝ := !![1 / 2, 1 / 2]
  have ua : U * A = 1 := by
    ext i j; fin_cases i; fin_cases j; norm_num [U, A, Matrix.mul_apply]
  have full : A.rank = 1 := le_antisymm (rank_le_width _) (by
    have h := rank_mul_le_right U A; rwa [ua, rank_one, Fintype.card_fin] at h)
  have inv : A.moorePenrose = U := by
    symm; apply IsMoorePenroseInverse.eq_moorePenrose
    refine ⟨by rw [Matrix.mul_assoc, ua, Matrix.mul_one], by rw [ua, Matrix.one_mul], ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, U, Matrix.mul_apply]
    · rw [ua, transpose_one]
  have opt : loss A ![0, 2] (A.moorePenrose *ᵥ ![0, 2]) = 2 := by
    rw [inv]; norm_num [loss, U, A, mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, opt⟩
  have all (s : Set.powersetCard (Fin 2) 1) : (M A s).det ≠ 0 := by
    obtain ⟨j, rfl⟩ := ofSingleton.surjective s; fin_cases j <;>
      norm_num [M, det_fin_one, submatrix_apply, index, A]
  have eq := (volume_sampling_loss_le A full ![0, 2]).2.2 all
  simp only [Nat.cast_one] at eq
  change mean A ![0, 2] = (1 + 1 : ℝ) * loss A ![0, 2] (A.moorePenrose *ᵥ ![0, 2]) at eq
  rw [eq, opt]; norm_num

-- Only row 0 has positive weight. Its solution is already optimal: 1 < 2·1.
example : mean B ![0, 1] = 1 ∧
    mean B ![0, 1] < 2 * loss B ![0, 1] (B.moorePenrose *ᵥ ![0, 1]) := by
  have m₀ : M B (ofSingleton 0) = 1 := by ext i j; fin_cases i; fin_cases j; simp [M, B, index]
  have m₁ : M B (ofSingleton 1) = 0 := by ext i j; fin_cases i; fin_cases j; simp [M, B, index]
  have eval : mean B ![0, 1] = 1 := by
    unfold mean; rw [← ofSingleton.sum_comp, ← ofSingleton.sum_comp (fun s ↦ (M B s).det ^ 2)]
    norm_num [Fin.sum_univ_two, m₀, m₁, loss, B, mulVec, dotProduct, index]
  have pinv : B.moorePenrose = Bᵀ := by
    symm; apply IsMoorePenroseInverse.eq_moorePenrose
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [B, Matrix.mul_apply, transpose_apply, Fin.sum_univ_two, vecHead, Function.swap]
  rw [eval, pinv]; norm_num [loss, B, mulVec, dotProduct, Fin.sum_univ_two]

end SamplingLossTests
