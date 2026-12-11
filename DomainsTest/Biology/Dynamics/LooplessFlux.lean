/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.LooplessFlux
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith

/-!
# Tests for the sign-pattern alternative

The loop direction on `!![1, -1]` with pattern `![1, 1]`, the reverse direction on the
same instance via `.mpr`, the certificate direction on `!![1, -1]` with pattern
`![1, -1]`, and a loop meeting a pattern with a zero entry, `![1, 1, 0]`, on `!![1, -1, 2]`.
-/

@[expose] public section

open Matrix
open Domains.Biology.Dynamics.LooplessFlux

namespace DomainsTest.Biology.Dynamics.LooplessFlux

/-- A loop with signs `(1, 1)` in the kernel of `!![1, -1]` rules out any certificate. -/
example : ¬∃ y : Fin 1 → ℝ, ∀ i, ((![1, 1] : Fin 2 → ℝ) i) ≠ 0 →
    Real.sign (((!![1, -1] : Matrix (Fin 1) (Fin 2) ℝ)ᵀ *ᵥ y) i) =
      (![1, 1] : Fin 2 → ℝ) i := by
  have hd : ∀ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i = -1 ∨
      (![1, 1] : Fin 2 → ℝ) i = 0 ∨ (![1, 1] : Fin 2 → ℝ) i = 1 := by
    intro i
    fin_cases i <;> simp
  have hloop : ∃ x : Fin 2 → ℝ, x ≠ 0 ∧
      (!![1, -1] : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ x = 0 ∧
      ∀ i, Real.sign (x i) = (![1, 1] : Fin 2 → ℝ) i ∨ Real.sign (x i) = 0 := by
    refine ⟨![1, 1], ?_, ?_, ?_⟩
    · intro h
      have h0 := congrFun h 0
      simp at h0
    · funext i
      fin_cases i
      simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
    · intro i
      fin_cases i <;> simp [Real.sign_one]
  exact (signPattern_alternative (!![1, -1] : Matrix (Fin 1) (Fin 2) ℝ) _ hd).mp hloop

/-- Absence of a certificate for `![1, 1]` on `!![1, -1]` yields a loop with signs
`(1, 1)` via `.mpr`. -/
example : ∃ x : Fin 2 → ℝ, x ≠ 0 ∧
    (!![1, -1] : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ x = 0 ∧
    Real.sign (x 0) = 1 ∧ Real.sign (x 1) = 1 := by
  have hd : ∀ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i = -1 ∨
      (![1, 1] : Fin 2 → ℝ) i = 0 ∨ (![1, 1] : Fin 2 → ℝ) i = 1 := by
    intro i
    fin_cases i <;> simp
  have hnocert : ¬∃ y : Fin 1 → ℝ, ∀ i, ((![1, 1] : Fin 2 → ℝ) i) ≠ 0 →
      Real.sign (((!![1, -1] : Matrix (Fin 1) (Fin 2) ℝ)ᵀ *ᵥ y) i) =
        (![1, 1] : Fin 2 → ℝ) i := by
    rintro ⟨y, hy⟩
    have h0 := hy 0 (by simp)
    have h1 := hy 1 (by simp)
    simp [Matrix.mulVec_apply_eq_sum] at h0 h1
    rw [Real.sign_neg] at h1
    rw [h0] at h1
    linarith
  obtain ⟨x, hx0, hAx, hsign⟩ :=
    (signPattern_alternative (!![1, -1] : Matrix (Fin 1) (Fin 2) ℝ) _ hd).mpr hnocert
  have h01 : x 0 = x 1 := by
    have h := congrFun hAx 0
    simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two] at h
    linarith
  have hx0' : x 0 ≠ 0 := by
    intro hz
    have hz1 : x 1 = 0 := h01 ▸ hz
    apply hx0
    funext i
    fin_cases i
    · exact hz
    · exact hz1
  have hx1' : x 1 ≠ 0 := by
    intro hz
    have hz0 : x 0 = 0 := h01.symm ▸ hz
    apply hx0
    funext i
    fin_cases i
    · exact hz0
    · exact hz
  have hs0 : Real.sign (x 0) = 1 := by
    rcases hsign 0 with h | h
    · simpa using h
    · rw [Real.sign_eq_zero_iff] at h
      exact absurd h hx0'
  have hs1 : Real.sign (x 1) = 1 := by
    rcases hsign 1 with h | h
    · simpa using h
    · rw [Real.sign_eq_zero_iff] at h
      exact absurd h hx1'
  exact ⟨x, hx0, hAx, hs0, hs1⟩

/-- A certificate with signs `(1, -1)` for `!![1, -1]` rules out any loop. -/
example : ¬∃ x : Fin 2 → ℝ, x ≠ 0 ∧
    (!![1, -1] : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ x = 0 ∧
    ∀ i, Real.sign (x i) = (![1, -1] : Fin 2 → ℝ) i ∨ Real.sign (x i) = 0 := by
  have hd : ∀ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i = -1 ∨
      (![1, -1] : Fin 2 → ℝ) i = 0 ∨ (![1, -1] : Fin 2 → ℝ) i = 1 := by
    intro i
    fin_cases i <;> simp
  have hcert : ∃ y : Fin 1 → ℝ, ∀ i, ((![1, -1] : Fin 2 → ℝ) i) ≠ 0 →
      Real.sign (((!![1, -1] : Matrix (Fin 1) (Fin 2) ℝ)ᵀ *ᵥ y) i) =
        (![1, -1] : Fin 2 → ℝ) i := by
    refine ⟨![1], fun i _ => ?_⟩
    fin_cases i <;> simp [Matrix.mulVec_apply_eq_sum, Real.sign_one, Real.sign_neg]
  intro hloop
  exact (signPattern_alternative (!![1, -1] : Matrix (Fin 1) (Fin 2) ℝ) _ hd).mp hloop hcert

/-- A loop meeting only the support of `![1, 1, 0]` on `!![1, -1, 2]` rules out any
certificate. -/
example : ¬∃ y : Fin 1 → ℝ, ∀ i, ((![1, 1, 0] : Fin 3 → ℝ) i) ≠ 0 →
    Real.sign (((!![1, -1, 2] : Matrix (Fin 1) (Fin 3) ℝ)ᵀ *ᵥ y) i) =
      (![1, 1, 0] : Fin 3 → ℝ) i := by
  have hd : ∀ i : Fin 3, (![1, 1, 0] : Fin 3 → ℝ) i = -1 ∨
      (![1, 1, 0] : Fin 3 → ℝ) i = 0 ∨ (![1, 1, 0] : Fin 3 → ℝ) i = 1 := by
    intro i
    fin_cases i <;> simp
  have hloop : ∃ x : Fin 3 → ℝ, x ≠ 0 ∧
      (!![1, -1, 2] : Matrix (Fin 1) (Fin 3) ℝ) *ᵥ x = 0 ∧
      ∀ i, Real.sign (x i) = (![1, 1, 0] : Fin 3 → ℝ) i ∨ Real.sign (x i) = 0 := by
    refine ⟨![1, 1, 0], ?_, ?_, ?_⟩
    · intro h
      have h0 := congrFun h 0
      simp at h0
    · funext i
      fin_cases i
      simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]
    · intro i
      fin_cases i <;> simp [Real.sign_one, Real.sign_zero]
  exact (signPattern_alternative (!![1, -1, 2] : Matrix (Fin 1) (Fin 3) ℝ) _ hd).mp hloop

end DomainsTest.Biology.Dynamics.LooplessFlux
