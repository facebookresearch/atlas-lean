/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import MathlibExt.Combinatorics.Additive.SquareWeightedOddTwoValuation

open MetaMathlibExt

private theorem four_mem_squareSet_eight : (4 : ZMod 8) ∈ squareSet 8 :=
  mem_squareSet_iff.mpr ⟨by decide, 2, by decide⟩

-- An even entry alone works, and two odd entries can be used together.
example : HasConsecutiveWeightedZeroSumSubseq (squareSet 8) ![1, 2] := by
  refine hasConsecutiveWeightedZeroSumSubseq_iff.mpr
    ⟨1, 1, le_rfl, fun _ => 4, fun _ _ => four_mem_squareSet_eight, ?_⟩
  rw [Finset.Icc_self, Finset.sum_singleton]
  decide

example : HasConsecutiveWeightedZeroSumSubseq (squareSet 8) ![1, 3] := by
  refine hasConsecutiveWeightedZeroSumSubseq_iff.mpr
    ⟨0, 1, by decide, fun _ => 4, fun _ _ => four_mem_squareSet_eight, ?_⟩
  rw [show Finset.Icc (0 : Fin 2) 1 = Finset.univ by decide, Fin.sum_univ_two]
  decide

-- Modulo two the sole natural weight representative is 1: this computes the Davenport constant
-- using the independently proved unit-weight case.
example : weightedDavenport (zmodWeightReps (squareSet 2)) (ZMod 2) = 2 := by
  have hreps : zmodWeightReps (squareSet 2) = {1} := by
    ext a
    rw [mem_zmodWeightReps, Finset.mem_singleton]
    constructor
    · rintro ⟨ha, hw⟩
      have hw₀ := (mem_squareSet_iff.mp hw).1
      by_contra h
      have : a = 0 := by omega
      exact hw₀ (by simp [this])
    · rintro rfl
      exact ⟨by decide, mem_squareSet_iff.mpr ⟨by decide, 1, by decide⟩⟩
  rw [hreps, weightedDavenport_singleton_one_zmod_two]

-- At modulus two, the singleton (1) fails; a pair contains a zero or is (1, 1).
example : (weightedConsecutiveDefiningSet 2 (squareSet 2)).Nonempty ∧
    weightedConsecutiveConstant 2 (squareSet 2) = 2 := by
  have hw : (1 : ZMod 2) ∈ squareSet 2 := mem_squareSet_iff.mpr ⟨by decide, 1, by decide⟩
  have hTwo : 2 ∈ weightedConsecutiveDefiningSet 2 (squareSet 2) := by
    refine mem_weightedConsecutiveDefiningSet.mpr ⟨by decide, fun S => ?_⟩
    have singleton (i : Fin 2) (hi : S i = 0) :
        HasConsecutiveWeightedZeroSumSubseq (squareSet 2) S :=
      hasConsecutiveWeightedZeroSumSubseq_iff.mpr
        ⟨i, i, le_rfl, fun _ => 1, fun _ _ => hw, by simp [hi]⟩
    by_cases h₀ : S 0 = 0
    · exact singleton 0 h₀
    by_cases h₁ : S 1 = 0
    · exact singleton 1 h₁
    have onlyOne (a : ZMod 2) (ha : a ≠ 0) : a = 1 := by
      have hlt := ZMod.val_lt a
      have hne : a.val ≠ 0 := by
        intro h
        exact ha (by rw [← ZMod.natCast_zmod_val a, h, Nat.cast_zero])
      have heq : a.val = 1 := by omega
      rw [← ZMod.natCast_zmod_val a, heq, Nat.cast_one]
    have a₀ := onlyOne (S 0) h₀
    have a₁ := onlyOne (S 1) h₁
    refine hasConsecutiveWeightedZeroSumSubseq_iff.mpr
      ⟨0, 1, by decide, fun _ => 1, fun _ _ => hw, ?_⟩
    rw [show Finset.Icc (0 : Fin 2) 1 = Finset.univ by decide, Fin.sum_univ_two, a₀, a₁]
    decide
  refine ⟨⟨2, hTwo⟩, (weightedConsecutiveConstant_eq_iff_isLeast (by decide)).mpr ⟨hTwo, ?_⟩⟩
  intro k hk
  obtain ⟨hk₀, hk⟩ := mem_weightedConsecutiveDefiningSet.mp hk
  by_contra! h
  obtain rfl : k = 1 := by omega
  obtain ⟨i, j, _, a, ha, hsum⟩ := hasConsecutiveWeightedZeroSumSubseq_iff.mp (hk fun _ => 1)
  have hij : j = i := Subsingleton.elim ..
  subst j
  exact (mem_squareSet_iff.mp (ha i (by simp))).1 (by simpa using hsum)

example : weightedDavenport (zmodWeightReps (squareSet 8)) (ZMod 8) = 2 ∧
    weightedConsecutiveConstant 8 (squareSet 8) = 2 := by
  have h : (8 : ℕ).factorization 2 = 3 := by
    rw [show 8 = 2 ^ 3 by decide, Nat.Prime.factorization_pow Nat.prime_two]
    simp
  exact (squareSet_constants_odd_twoValuation 8 (by decide) ⟨4, rfl⟩ (h ▸ ⟨1, rfl⟩)).2
