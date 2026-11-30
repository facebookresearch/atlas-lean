/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.HeckeCosetRepsAdjugate

open Matrix MatrixGroups CongruenceSubgroup ModularForm

#check @CuspForm.val_heckeUpperMatrix_eq_map
#check @CuspForm.val_heckeDiagMatrix_eq_map
#check @CuspForm.adjugate_upper
#check @CuspForm.adjugate_diag
#check @CuspForm.exists_diag_mul_eq_mul_diag
#check @CuspForm.slash_two_adjugate_slash

-- `adj !![1, 3; 0, 5] = !![5, -3; 0, 1]`, which is `!![1, -3; 0, 1] * diag(5, 1)`.
example : (!![1, 3; 0, 5] : Matrix (Fin 2) (Fin 2) ℤ).adjugate = !![5, -3; 0, 1] := by
  rw [CuspForm.adjugate_upper]
  ext i k
  fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

-- `adj diag(7, 1) = diag(1, 7)`.
example : (!![7, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).adjugate = !![1, 0; 0, 7] :=
  CuspForm.adjugate_diag 7

-- For `p = 2` and `N = 3`, `diag(2, 1) γ' = γ diag(1, 2)` with `γ, γ' ∈ Γ₀(3)`.
example : ∃ γ ∈ Gamma0 3, ∃ γ' ∈ Gamma0 3,
    !![((2 : ℕ) : ℤ), 0; 0, 1] * (γ' : Matrix (Fin 2) (Fin 2) ℤ) =
      (γ : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 0; 0, ((2 : ℕ) : ℤ)] :=
  CuspForm.exists_diag_mul_eq_mul_diag Nat.prime_two (by decide)

-- In weight `2`, slashing by `adj !![1, 1; 0, 2]` and then by `!![1, 1; 0, 2]` is the identity.
example (h₁ : (!![1, 1; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ).adjugate.det ≠ 0)
    (h₂ : (!![1, 1; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ).det ≠ 0) (f : UpperHalfPlane → ℂ) :
    (f ∣[(2 : ℤ)] GeneralLinearGroup.map (Rat.castHom ℝ) (CuspForm.intMatrixToGL _ h₁))
      ∣[(2 : ℤ)] GeneralLinearGroup.map (Rat.castHom ℝ) (CuspForm.intMatrixToGL _ h₂) = f :=
  CuspForm.slash_two_adjugate_slash _ (by simp [Matrix.det_fin_two_of]) h₁ h₂ f
