/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.MajorizationPermutations
import Mathlib.Data.Fin.VecNotation

/-! # Tests for majorization as permutation mixing -/

open Finset Matrix MathlibExt.LinearAlgebra.Matrix.MajorizationWanted

-- A constant vector is obtained by mixing two distinct permutations, not by either one alone.
-- The shift is arbitrary, so this also exercises inputs with negative coordinates.
private theorem constant_is_mixture (a : ℝ) :
    ∃ w : Equiv.Perm (Fin 2) → ℝ, (∀ σ, 0 ≤ w σ) ∧ (∑ σ, w σ) = 1 ∧
      (fun _ ↦ a) = ∑ σ : Equiv.Perm (Fin 2), w σ • (σ.permMatrix ℝ *ᵥ ![a + 1, a - 1]) := by
  apply majorize_iff_exists_sum_perm.mp
  constructor
  · simp [Fin.sum_univ_two]
    ring
  · intro s
    have hcard : s.card ≤ 2 := by simpa using s.card_le_univ
    have hs : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
    rcases hs with hs | hs | hs
    · obtain rfl := Finset.card_eq_zero.mp hs
      exact ⟨∅, rfl, le_rfl⟩
    · refine ⟨{0}, by simp [hs], ?_⟩
      simp [Finset.sum_const, hs, le_add_iff_nonneg_right]
    · obtain rfl := s.eq_univ_of_card (by simpa using hs)
      exact ⟨univ, rfl, by simp [Fin.sum_univ_two, two_mul]⟩

example : ∃ w : Equiv.Perm (Fin 2) → ℝ, (∀ σ, 0 ≤ w σ) ∧ (∑ σ, w σ) = 1 ∧
    (fun _ ↦ 1) = ∑ σ : Equiv.Perm (Fin 2), w σ • (σ.permMatrix ℝ *ᵥ ![2, 0]) := by
  simpa only [one_add_one_eq_two, sub_self] using constant_is_mixture 1

-- The reverse pair has equal totals, but the singleton containing 2 violates majorization.
example : ¬ ∃ w : Equiv.Perm (Fin 2) → ℝ, (∀ σ, 0 ≤ w σ) ∧ (∑ σ, w σ) = 1 ∧
    ![2, 0] = ∑ σ : Equiv.Perm (Fin 2), w σ • (σ.permMatrix ℝ *ᵥ fun _ ↦ 1) := by
  intro h
  obtain ⟨t, ht, hle⟩ := (majorize_iff_exists_sum_perm.mpr h).2 {0}
  have ht' : t.card = 1 := by simpa using ht
  norm_num [Finset.sum_const, ht'] at hle

example (x y : Fin 0 → ℝ) :
    ∃ w : Equiv.Perm (Fin 0) → ℝ, (∀ σ, 0 ≤ w σ) ∧ (∑ σ, w σ) = 1 ∧
      x = ∑ σ : Equiv.Perm (Fin 0), w σ • (σ.permMatrix ℝ *ᵥ y) := by
  apply majorize_iff_exists_sum_perm.mp
  refine ⟨by simp, fun s ↦ ⟨s, rfl, ?_⟩⟩
  have hs : s = ∅ := Finset.eq_empty_of_forall_notMem fun i ↦ Fin.elim0 i
  simp [hs]
