/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.ZINBWaVENuclearNorm
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Tests for the ZINB-WaVE nuclear-norm penalty

Concrete rectangular factors exercise
`WantedExt.Biology.ZINBWaVENuclearNormWanted.nuclear_norm_factor_penalty`
with unequal weights, unequal dimensions, and a zero singular value.
-/

namespace DomainsTest.Biology.Omics.ZINBWaVENuclearNorm

open WantedExt.Biology.ZINBWaVENuclearNormWanted
open Domains.Biology.Omics.ZINBWaVE (rowsSq)
open MathlibExt.LinearAlgebra.Matrix.LowRankRecovery (nuclearNorm)
open scoped Matrix MatrixOrder

private def R : Matrix (Fin 2) (Fin 3) ℝ := !![4, 0, 0; 0, 0, 0]
private def U : Matrix (Fin 2) (Fin 2) ℝ := 1
private def σ : Fin 2 → ℝ := ![4, 0]
private def V : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0]

private theorem thin_svd :
    (∀ k, 0 ≤ σ k) ∧ Uᵀ * U = 1 ∧ V * Vᵀ = 1 ∧
      R = U * Matrix.diagonal σ * V := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> norm_num [σ]
  · simp [U]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [V, Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [R, U, σ, V, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem nuclear_four : nuclearNorm R = 4 := by
  obtain ⟨hσ, hU, hV, hR⟩ := thin_svd
  have hall := nuclear_norm_factor_penalty 2 3 R
  rw [show min 2 3 = 2 by decide] at hall
  have h := (hall.2.2.2 U σ V hσ hU hV hR).1
    1 1 (by norm_num) (by norm_num)
  norm_num [factorPenalty, rowsSq, U, σ, V, Matrix.diagonal_apply,
    Matrix.mul_apply, Fin.sum_univ_succ] at h
  exact h.2.symm

example : nuclearNorm R = Matrix.trace (CFC.sqrt (Rᵀ * R)) ∧ nuclearNorm R = 4 :=
  ⟨(nuclear_norm_factor_penalty 2 3 R).1, nuclear_four⟩

example :
    IsLeast {c : ℝ | ∃ (K : ℕ) (S : Matrix (Fin 2) (Fin K) ℝ)
      (T : Matrix (Fin K) (Fin 3) ℝ), R = S * T ∧ c = factorPenalty 1 16 S T} 16 := by
  have h := (nuclear_norm_factor_penalty 2 3 R).2.1 1 16 (by norm_num) (by norm_num)
  norm_num [nuclear_four] at h
  exact h

example :
    let S := (16 : ℝ) ^ (1 / 4 : ℝ) • (U * Matrix.diagonal (fun k => Real.sqrt (σ k)))
    let T := (1 / 16 : ℝ) ^ (1 / 4 : ℝ) • (Matrix.diagonal (fun k => Real.sqrt (σ k)) * V)
    R = S * T ∧ factorPenalty 1 16 S T = 16 := by
  obtain ⟨hσ, hU, hV, hR⟩ := thin_svd
  have hall := nuclear_norm_factor_penalty 2 3 R
  rw [show min 2 3 = 2 by decide] at hall
  have h := (hall.2.2.2 U σ V hσ hU hV hR).1 1 16 (by norm_num) (by norm_num)
  norm_num [nuclear_four] at h ⊢
  exact h

example : factorPenalty 1 16 R (1 : Matrix (Fin 3) (Fin 3) ℝ) = 32 ∧ (16 : ℝ) < 32 := by
  norm_num [factorPenalty, rowsSq, R, Fin.sum_univ_succ]

example :
    IsLeast {c : ℝ | ∃ (K : ℕ) (W : Matrix (Fin 2) (Fin K) ℝ)
      (α : Matrix (Fin K) (Fin 3) ℝ), R = W * α ∧ c = balancedFactorPenalty 6 W α}
      (24 / Real.sqrt 6) := by
  have h := (nuclear_norm_factor_penalty 2 3 R).2.2.1 6
    (by norm_num) (by norm_num) (by norm_num)
  norm_num only [Nat.cast_ofNat, nuclear_four, show (2 : ℝ) * 3 = 6 by norm_num] at h
  convert h using 1; ring

private noncomputable def W : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 / 3 : ℝ) ^ (1 / 4 : ℝ) • (U * Matrix.diagonal (fun k => Real.sqrt (σ k)))
private noncomputable def α : Matrix (Fin 2) (Fin 3) ℝ :=
  (3 / 2 : ℝ) ^ (1 / 4 : ℝ) • (Matrix.diagonal (fun k => Real.sqrt (σ k)) * V)

example : R = W * α ∧ balancedFactorPenalty 6 W α = 24 / Real.sqrt 6 ∧
    (∑ i, W i 0 ^ 2) / 2 = 4 / Real.sqrt 6 ∧
    (∑ j, α 0 j ^ 2) / 3 = 4 / Real.sqrt 6 ∧
    (∑ i, W i 1 ^ 2) / 2 = 0 ∧ (∑ j, α 1 j ^ 2) / 3 = 0 := by
  obtain ⟨hσ, hU, hV, hR⟩ := thin_svd
  have hall := nuclear_norm_factor_penalty 2 3 R
  rw [show min 2 3 = 2 by decide] at hall
  obtain ⟨hreconstruct, hpenalty, hdirections⟩ :=
    (hall.2.2.2 U σ V hσ hU hV hR).2
      6 (by norm_num) (by norm_num) (by norm_num)
  norm_num only [Nat.cast_ofNat, nuclear_four, show (2 : ℝ) * 3 = 6 by norm_num]
    at hreconstruct hpenalty hdirections
  have hzero := hdirections (0 : Fin 2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [W, α] using hreconstruct
  · convert hpenalty using 1 <;> first | rfl | ring
  · simpa [W, α, σ] using hzero.1
  · simpa [W, α, σ] using hzero.2
  · simp [W, σ]
  · simp [α, σ]

end DomainsTest.Biology.Omics.ZINBWaVENuclearNorm
