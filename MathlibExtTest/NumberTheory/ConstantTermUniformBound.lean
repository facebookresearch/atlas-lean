/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ConstantTermLinearRepresentation

/-! # Tests for bounded-prefix detection of constant-term divisibility -/

open AddMonoidAlgebra MetaMathlibExt

private noncomputable def P : AddMonoidAlgebra ℤ (Fin 1 → ℤ) := single 0 2

private theorem degree_le : laurentDeg P ≤ 0 := by
  classical
  rw [laurentDeg_le_iff]
  intro j hj i
  have h : j = 0 := by
    by_contra hne
    have hzero : P.coeff j = 0 := by simp [P, Ne.symm hne]
    exact Finsupp.mem_support_iff.mp hj hzero
  subst j
  simp

-- For the constant polynomial 2, the first hit modulo 2 is at exponent 1, not 0.
example : laurentDeg P ≤ 0 ∧ ¬ (2 : ℤ) ∣ (P ^ (0 : ℕ)).coeff 0 ∧
    (2 : ℤ) ∣ (P ^ (1 : ℕ)).coeff 0 := by
  refine ⟨degree_le, ?_, ?_⟩
  · rw [pow_zero, AddMonoidAlgebra.one_def, coeff_single, Finsupp.single_eq_same]
    decide
  · simp [P]

example : ∃ B : ℕ, ∃ n < B, (2 : ℤ) ∣ (P ^ n).coeff 0 := by
  obtain ⟨B, hB⟩ := exists_bound_constantTerm_pow_dvd (p := 2) (by decide) 1 0
  exact ⟨B, hB P degree_le ⟨1, by simp [P]⟩⟩
