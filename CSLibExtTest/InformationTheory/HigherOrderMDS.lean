/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.InformationTheory.HigherOrderMDS
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for higher order MDS codes

A rational parity code of length three and dimension two exercises erasure correction,
Singleton distance and positive-order monotonicity. The zero code also exercises the
unrestricted first equivalence. A full-rank generator with a zero column supplies a
negative example.

## References

* J. Brakensiek, S. Gopi, V. Makam, "Lower bounds for maximally recoverable tensor codes and
  higher order MDS codes", IEEE Transactions on Information Theory 68(11) (2022);
  arXiv:2107.10822.
* J. Brakensiek, S. Gopi, V. Makam, "Generic Reed-Solomon codes achieve list-decoding capacity",
  STOC 2023; SIAM Journal on Computing (2024); arXiv:2206.05256.
-/

namespace CSLibExtTest.InformationTheory.HigherOrderMDS

open Matrix Module Cslib.CodingTheory Cslib.CodingTheory.HigherOrderMDS

private def parityGenerator : Matrix (Fin 2) (Fin 3) ℚ :=
  ![![1, 0, 1], ![0, 1, 1]]

private theorem parity_rank : parityGenerator.rank = 2 := by
  let c : Fin 2 → Fin 3 := Fin.castLE (by decide)
  have hd : (parityGenerator.submatrix id c).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    change (1 : ℚ) * 1 - 0 * 0 ≠ 0
    norm_num
  have hr := Matrix.rank_of_det_ne_zero hd
  have hl := Matrix.rank_submatrix_le parityGenerator id c
  have hu := parityGenerator.rank_le_card_height
  rw [hr] at hl
  simp only [Fintype.card_fin] at hl hu
  omega

private theorem parity_mds : IsMDS (LinearCode.ofGenerator parityGenerator) := by
  classical
  intro S hS c₁ hc₁ c₂ hc₂ heq
  rw [LinearCode.finrank_ofGenerator, parity_rank] at hS
  norm_num at hS
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hS
  obtain ⟨x, rfl⟩ := LinearCode.mem_ofGenerator.mp hc₁
  obtain ⟨y, rfl⟩ := LinearCode.mem_ofGenerator.mp hc₂
  have hxy : x 0 = y 0 ∧ x 1 = y 1 := by
    fin_cases j
    · have h₁ := heq 1 (by simp)
      have h₂ := heq 2 (by simp)
      simp [LinearCode.encode, parityGenerator, vecMul, dotProduct, Fin.sum_univ_two] at h₁ h₂
      rw [h₁] at h₂
      exact ⟨add_right_cancel h₂, h₁⟩
    · have h₀ := heq 0 (by simp)
      have h₂ := heq 2 (by simp)
      simp [LinearCode.encode, parityGenerator, vecMul, dotProduct, Fin.sum_univ_two] at h₀ h₂
      rw [h₀] at h₂
      exact ⟨h₀, add_left_cancel h₂⟩
    · have h₀ := heq 0 (by simp)
      have h₁ := heq 1 (by simp)
      simpa [LinearCode.encode, parityGenerator, vecMul, dotProduct, Fin.sum_univ_two] using
        And.intro h₀ h₁
  have h : x = y := by
    ext i
    fin_cases i
    · exact hxy.1
    · exact hxy.2
  exact congrArg (LinearCode.encode parityGenerator) h

private theorem parity_nonzero : LinearCode.ofGenerator parityGenerator ≠ ⊥ := by
  intro h
  have hc := LinearCode.encode_mem_ofGenerator parityGenerator ![1, 0]
  rw [h, Submodule.mem_bot] at hc
  have h₀ := congrFun hc 0
  norm_num [LinearCode.encode, parityGenerator, vecMul, dotProduct, Fin.sum_univ_two] at h₀

private theorem parity_higherOrder_two : IsHigherOrderMDS 2 parityGenerator :=
  (isHigherOrderMDS_two_iff_isMDS_and_of_le parityGenerator parity_rank).1.mpr parity_mds

example : (LinearCode.ofGenerator parityGenerator).minDist = (2 : ℕ) := by
  have h := (isHigherOrderMDS_two_iff_isMDS_and_of_le parityGenerator parity_rank).2.1
    parity_nonzero |>.mp parity_higherOrder_two
  simpa only [LinearCode.finrank_ofGenerator, parity_rank] using h

example : IsHigherOrderMDS 1 parityGenerator :=
  (isHigherOrderMDS_two_iff_isMDS_and_of_le parityGenerator parity_rank).2.2
    2 1 (by decide) (by decide) parity_higherOrder_two

example (h : IsHigherOrderMDS 4 parityGenerator) : IsHigherOrderMDS 3 parityGenerator :=
  (isHigherOrderMDS_two_iff_isMDS_and_of_le parityGenerator parity_rank).2.2
    4 3 (by decide) (by decide) h

example : IsHigherOrderMDS 2 (0 : Matrix (Fin 0) (Fin 3) ℚ) := by
  have hr : (0 : Matrix (Fin 0) (Fin 3) ℚ).rank = 0 := by
    have h := (0 : Matrix (Fin 0) (Fin 3) ℚ).rank_le_card_height
    simpa only [Fintype.card_fin, Nat.le_zero] using h
  have hz : LinearCode.ofGenerator (0 : Matrix (Fin 0) (Fin 3) ℚ) = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    rw [LinearCode.finrank_ofGenerator, hr]
  apply (isHigherOrderMDS_two_iff_isMDS_and_of_le _ hr).1.mpr
  rw [hz]
  intro S _ c₁ hc₁ c₂ hc₂ _
  rw [Submodule.mem_bot] at hc₁ hc₂
  exact hc₁.trans hc₂.symm

private def uncodedGenerator : Matrix (Fin 2) (Fin 3) ℚ :=
  ![![1, 0, 0], ![0, 1, 0]]

example : ¬IsHigherOrderMDS 2 uncodedGenerator := by
  have hr : uncodedGenerator.rank = 2 := by
    let c : Fin 2 → Fin 3 := Fin.castLE (by decide)
    have hd : (uncodedGenerator.submatrix id c).det ≠ 0 := by
      rw [Matrix.det_fin_two]
      change (1 : ℚ) * 1 - 0 * 0 ≠ 0
      norm_num
    have h := Matrix.rank_submatrix_le uncodedGenerator id c
    rw [Matrix.rank_of_det_ne_zero hd] at h
    have hu := uncodedGenerator.rank_le_card_height
    simp only [Fintype.card_fin] at h hu
    omega
  intro h
  have hm := (isHigherOrderMDS_two_iff_isMDS_and_of_le uncodedGenerator hr).1.mp h
  have heq := hm {0} (by rw [LinearCode.finrank_ofGenerator, hr]; decide)
    (LinearCode.encode uncodedGenerator ![1, 0])
    (LinearCode.encode_mem_ofGenerator uncodedGenerator ![1, 0])
    0 (LinearCode.ofGenerator uncodedGenerator).zero_mem (by
      intro i hi
      fin_cases i <;>
        simp_all [LinearCode.encode, uncodedGenerator, vecMul, dotProduct, Fin.sum_univ_two])
  have h₀ := congrFun heq 0
  norm_num [LinearCode.encode, uncodedGenerator, vecMul, dotProduct, Fin.sum_univ_two] at h₀

end CSLibExtTest.InformationTheory.HigherOrderMDS
