/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.HighDimensional.SparseEigenvalues
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# Tests for restricted and sparse eigenvalues

* Boundary: no unit vector is `0`-sparse, so both sparse eigenvalues at `m = 0` are `0`.
* Use: every sparse eigenvalue of the identity matrix is `1`.
* Use: the restricted eigenvalue of the `1 × 1` identity matrix with `s = 1` is `1`, and with
  `s = 0` it is `0` (no support is allowed).
* The empirical Gram matrix of two copies of the constant regressor `1` is the identity.
-/

@[expose] public section

open Finset Matrix

namespace MathlibExtTest.Probability.Statistics.HighDimensional.SparseEigenvalues

open MathlibExt.Probability.Statistics.HighDimensional

/-- Boundary: no unit vector has no nonzero coordinate. -/
example (p : ℕ) : sparseUnitSphere p 0 = ∅ := by
  ext δ
  simp only [sparseUnitSphere, Set.mem_ofPred_eq, nonpos_iff_eq_zero, hammingNorm_eq_zero,
    Set.mem_empty_iff_false, iff_false, not_and]
  rintro rfl
  simp

/-- Boundary: hence both sparse eigenvalues at `m = 0` are `0`. -/
example (p : ℕ) (M : Matrix (Fin p) (Fin p) ℝ) :
    sparseEigenvalueMin 0 M = 0 ∧ sparseEigenvalueMax 0 M = 0 := by
  have h : sparseUnitSphere p 0 = ∅ := by
    ext δ
    simp only [sparseUnitSphere, Set.mem_ofPred_eq, nonpos_iff_eq_zero, hammingNorm_eq_zero,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro rfl
    simp
  simp [sparseEigenvalueMin, sparseEigenvalueMax, h]

/-- Use: on unit vectors the quadratic form of the identity matrix is `1`, so for `m ≥ 1` and
`p ≥ 1` both sparse eigenvalues of the identity matrix are `1`. -/
example {p m : ℕ} (hm : 1 ≤ m) (hp : 0 < p) :
    sparseEigenvalueMin m (1 : Matrix (Fin p) (Fin p) ℝ) = 1 ∧
      sparseEigenvalueMax m (1 : Matrix (Fin p) (Fin p) ℝ) = 1 := by
  obtain ⟨δ₁, h₁, δ₂, h₂, -, -, hmin, hmax⟩ :=
    exists_isMinOn_sparseEigenvalueMin_isMaxOn_sparseEigenvalueMax hm hp
      (1 : Matrix (Fin p) (Fin p) ℝ)
  have key : ∀ δ ∈ sparseUnitSphere p m, δ ⬝ᵥ (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ δ = 1 := by
    intro δ hδ
    rw [one_mulVec, dotProduct, ← hδ.2]
    exact sum_congr rfl fun j _ => (sq (δ j)).symm
  exact ⟨hmin.trans (key δ₁ h₁), hmax.trans (key δ₂ h₂)⟩

/-- Use: the restricted eigenvalue of the `1 × 1` identity matrix with `s = 1` is `1`, for every
`C ≥ 0`. -/
example {C : ℝ} (hC : 0 ≤ C) : restrictedEigenvalueSq 1 C (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
  obtain ⟨T, -, δ, hδ, hκ, -⟩ :=
    exists_isMinOn_restrictedEigenvalueSq le_rfl one_pos hC (1 : Matrix (Fin 1) (Fin 1) ℝ)
  rw [hκ]
  have hδ0 : δ 0 ≠ 0 := fun h => hδ.2 (funext fun j => by fin_cases j; exact h)
  have hT : T = {0} := by
    rcases Finset.eq_empty_or_nonempty T with hTe | ⟨j, hj⟩
    · exfalso
      have h := hδ.1
      simp only [MathlibExt.Probability.Statistics.LassoRestrictedEigenvalue.cone, hTe,
        Set.mem_ofPred_eq, compl_empty, sum_empty, mul_zero, univ_unique, Fin.default_eq_zero,
        sum_singleton] at h
      exact hδ0 (abs_nonpos_iff.1 h)
    · ext i
      fin_cases i
      fin_cases j
      simpa using hj
  subst hT
  simp only [one_mulVec, dotProduct, univ_unique, Fin.default_eq_zero, sum_singleton, sq_abs,
    Nat.cast_one, one_mul]
  field_simp

/-- Use: with `s = 0` no support is allowed, so the restricted eigenvalue is `0`. -/
example (C : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) : restrictedEigenvalueSq 0 C M = 0 := by
  simp only [restrictedEigenvalueSq, nonpos_iff_eq_zero, card_eq_zero, exists_eq_left,
    CharP.cast_eq_zero, zero_mul, zero_div]
  by_cases h : ∃ δ, δ ∈ restrictedSet C (∅ : Finset (Fin 2))
  · simp [h]
  · simp [h]

/-- The empirical Gram matrix of two copies of the constant regressor `1 ∈ ℝ¹` is the identity
matrix. -/
example : empiricalGram (fun _ : Fin 2 => fun _ : Fin 1 => (1 : ℝ)) = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [empiricalGram, vecMulVec]

end MathlibExtTest.Probability.Statistics.HighDimensional.SparseEigenvalues
