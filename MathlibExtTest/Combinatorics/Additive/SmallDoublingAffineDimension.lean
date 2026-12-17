/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Additive.SmallDoublingAffineDimension

/-! Client checks for the lattice small-doubling theorem. -/

open scoped Pointwise

private def twoPoints : Finset (Fin 1 → ℤ) := {0, 1}

private theorem twoPoints_nonempty : twoPoints.Nonempty := by
  unfold twoPoints
  exact Finset.insert_nonempty _ _

private theorem twoPoints_doubling :
    ((twoPoints + twoPoints).card : ℝ) / twoPoints.card = 3 / 2 := by
  have hcard : twoPoints.card = 2 := by decide
  have hsum : (twoPoints + twoPoints).card = 3 := by decide
  rw [hcard, hsum]
  norm_num

-- A non-singleton input cannot be passed to the theorem at the singleton's bound.
private theorem twoPoints_not_doubling_one :
    ¬ ((twoPoints + twoPoints).card : ℝ) / twoPoints.card ≤ 1 := by
  rw [twoPoints_doubling]
  norm_num

-- Removing nonemptiness makes the density conclusion impossible for the empty input.
private theorem empty_input_violates_density (c C : ℝ) :
    ¬ ∃ B : Finset (Fin 1 → ℤ), B ⊆ ∅ ∧
      Real.exp (-C * (Real.log 1) ^ (2 - 1 / c)) ≤ (B.card : ℝ) / (∅ : Finset (Fin 1 → ℤ)).card := by
  rintro ⟨B, _, hB⟩
  exact (not_le_of_gt (Real.exp_pos _)) (by simpa using hB)

section

variable (c : ℝ)
  (hcover : ∃ M : ℝ, 0 < M ∧ ∀ (n : ℕ) (S : Finset (Fin n → ZMod 2)) (K : ℝ),
    S.Nonempty → 2 ≤ K → ((S + S).card : ℝ) / S.card ≤ K →
    ∃ H : Submodule (ZMod 2) (Fin n → ZMod 2), Nat.card H ≤ S.card ∧
      CovByVAdd (Fin n → ZMod 2) (Real.exp (M * (Real.log K) ^ c))
        (S : Set (Fin n → ZMod 2)) (H : Set (Fin n → ZMod 2)))

-- The lattice theorem applies to a two-point set at its exact doubling ratio, below two.
include hcover in
private theorem twoPoints_client :
    ∃ C : ℝ, 0 < C ∧ ∃ B ⊆ twoPoints, B.Nonempty ∧
      Real.exp (-C * (Real.log (3 / 2)) ^ (2 - 1 / c)) ≤ (B.card : ℝ) / twoPoints.card ∧
      (Module.finrank ℝ (vectorSpan ℝ
        ((fun a : Fin 1 → ℤ => fun i => (a i : ℝ)) '' (B : Set (Fin 1 → ℤ)))) : ℝ) ≤
        (40 / Real.log 2) * Real.log (3 / 2) := by
  obtain ⟨C, hC, h⟩ := Finset.exists_subset_finrank_vectorSpan_le_of_small_doubling c hcover
  obtain ⟨B, hB, hsize, hdim⟩ := h 1 twoPoints (3 / 2) twoPoints_nonempty twoPoints_doubling.le
  have hne : B.Nonempty := by
    apply Finset.card_pos.mp
    by_contra! hzero
    simpa [Nat.eq_zero_of_le_zero hzero] using (Real.exp_pos _).trans_le hsize
  exact ⟨C, hC, B, hB, hne, hsize, hdim⟩

-- At K = 1 the subset of a singleton must be the singleton and has dimension zero.
include hcover in
private theorem singleton_client :
    ∃ B ⊆ ({1} : Finset (Fin 1 → ℤ)), B.card = 1 ∧
      Module.finrank ℝ (vectorSpan ℝ
        ((fun a : Fin 1 → ℤ => fun i => (a i : ℝ)) '' (B : Set (Fin 1 → ℤ)))) = 0 := by
  let A : Finset (Fin 1 → ℤ) := {1}
  obtain ⟨C, _, h⟩ := Finset.exists_subset_finrank_vectorSpan_le_of_small_doubling c hcover
  have hA : A.Nonempty := Finset.singleton_nonempty _
  have hK : ((A + A).card : ℝ) / A.card ≤ 1 := by simp [A]
  obtain ⟨B, hB, hsize, hdim⟩ := h 1 A 1 hA hK
  have hpos : (0 : ℝ) < B.card := by
    simpa [A] using (Real.exp_pos (-C * (Real.log 1) ^ (2 - 1 / c))).trans_le hsize
  have hcard := Finset.card_le_card hB
  have hle : B.card ≤ 1 := by simpa [A] using hcard
  refine ⟨B, hB, Nat.le_antisymm hle (Nat.succ_le_of_lt (by exact_mod_cast hpos)), ?_⟩
  have hdim' : (Module.finrank ℝ (vectorSpan ℝ
      ((fun a : Fin 1 → ℤ => fun i => (a i : ℝ)) '' (B : Set (Fin 1 → ℤ)))) : ℝ) ≤ 0 := by
    simpa using hdim
  exact Nat.eq_zero_of_le_zero (by exact_mod_cast hdim')

end
