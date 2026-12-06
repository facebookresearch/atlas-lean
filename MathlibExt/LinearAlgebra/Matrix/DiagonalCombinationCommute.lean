/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Commuting with a separating combination of two diagonal matrices

If a matrix `V` commutes with the diagonal matrix of `μ_H λ_H + μ_S λ_S`, and this combination
separates the pairs `(λ_H i, λ_S i)` (distinct pairs give distinct values), then `V` commutes with both
`diag λ_H` and `diag λ_S`.

## Main declarations

* `Matrix.commute_diagonal_of_commute_diagonal_add_smul`
-/

@[expose] public section

namespace Matrix

/-- Over a field `F`, if `V` commutes with `diag (μ_H λ_H + μ_S λ_S)` and the combination separates
the pairs `(λ_H i, λ_S i)`, then `V` commutes with `diag λ_H` and with `diag λ_S`. -/
theorem commute_diagonal_of_commute_diagonal_add_smul {n : ℕ} {F : Type*} [Field F]
    [DecidableEq (Fin n)]
    (lambdaH lambdaS : Fin n → F) (muH muS : F)
    (V : Matrix (Fin n) (Fin n) F)
    (hcomm :
      V * Matrix.diagonal (fun i => muH * lambdaH i + muS * lambdaS i) =
        Matrix.diagonal (fun i => muH * lambdaH i + muS * lambdaS i) * V)
    (hsep :
      ∀ i j : Fin n,
        lambdaH i ≠ lambdaH j ∨ lambdaS i ≠ lambdaS j →
          muH * lambdaH i + muS * lambdaS i ≠
            muH * lambdaH j + muS * lambdaS j) :
    V * Matrix.diagonal lambdaH = Matrix.diagonal lambdaH * V ∧
      V * Matrix.diagonal lambdaS = Matrix.diagonal lambdaS * V := by
  have key : ∀ i j : Fin n, V i j ≠ 0 → lambdaH i = lambdaH j ∧ lambdaS i = lambdaS j := by
    intro i j hVij
    by_contra h
    push Not at h
    have hne : lambdaH i ≠ lambdaH j ∨ lambdaS i ≠ lambdaS j := by
      by_contra hall
      push Not at hall
      exact h hall.1 hall.2
    have hsepij := hsep i j hne
    have heq : V i j * (muH * lambdaH j + muS * lambdaS j) =
        (muH * lambdaH i + muS * lambdaS i) * V i j := by
      have h1 := congr_fun (congr_fun hcomm i) j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
      exact h1
    have hdiff : muH * lambdaH j + muS * lambdaS j ≠ muH * lambdaH i + muS * lambdaS i :=
      Ne.symm hsepij
    have hmul : V i j * (muH * lambdaH j + muS * lambdaS j) -
        V i j * (muH * lambdaH i + muS * lambdaS i) = 0 := by
      linear_combination heq
    rw [← mul_sub] at hmul
    cases mul_eq_zero.mp hmul with
    | inl h => exact hVij h
    | inr h => exact hdiff (sub_eq_zero.mp h)
  constructor
  · ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hV : V i j = 0
    · simp [hV]
    · rw [(key i j hV).1]; ring
  · ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hV : V i j = 0
    · simp [hV]
    · rw [(key i j hV).2]; ring

end Matrix
