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
#check @Matrix.adjugate_fin_two_of_one_zero_eq_mul
#check @ModularForm.slash_two_adjugate_slash

-- `adj !![1, 3; 0, 5] = !![5, -3; 0, 1]`, which is `!![1, -3; 0, 1] * diag(5, 1)`.
example : (!![1, 3; 0, 5] : Matrix (Fin 2) (Fin 2) ℤ).adjugate = !![5, -3; 0, 1] := by
  rw [Matrix.adjugate_fin_two_of_one_zero_eq_mul]
  ext i k
  fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

-- `adj diag(7, 1) = diag(1, 7)`, by Mathlib's `Matrix.adjugate_fin_two_of`.
example : (!![7, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).adjugate = !![1, 0; 0, 7] := by
  rw [Matrix.adjugate_fin_two_of, neg_zero]

-- For a prime `p` not dividing `N`, `diag(p, 1) γ' = γ diag(1, p)` with `γ, γ' ∈ Γ₀(N)`, from
-- main's `mem_doubleCoset_diag_iff` and `mem_intSet_mul_iff`.
example {N p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N) :
    ∃ γ ∈ Gamma0 N, ∃ γ' ∈ Gamma0 N,
      !![(p : ℤ), 0; 0, 1] * (γ' : Matrix (Fin 2) (Fin 2) ℤ) =
        (γ : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 0; 0, (p : ℤ)] := by
  obtain ⟨g₁, h₁, g₂, h₂, hy⟩ :=
    (mem_intSet_mul_iff (Gamma0 N) !![1, 0; 0, (p : ℤ)] !![(p : ℤ), 0; 0, 1]).1
      ((mem_doubleCoset_diag_iff hp hpN !![(p : ℤ), 0; 0, 1]).2
        ⟨by simp [Matrix.det_fin_two_of], by simp⟩)
  refine ⟨g₁, h₁, g₂⁻¹, (Gamma0 N).inv_mem h₂, ?_⟩
  have hinv :
      (g₂ : Matrix (Fin 2) (Fin 2) ℤ) * ((g₂⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 :=
    congrArg Subtype.val (mul_inv_cancel g₂)
  rw [hy, Matrix.mul_assoc _ (g₂ : Matrix (Fin 2) (Fin 2) ℤ), hinv, Matrix.mul_one]

-- In weight `2`, slashing by `adj !![1, 1; 0, 2]` and then by `!![1, 1; 0, 2]` is the identity.
example (h₁ : (!![1, 1; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ).adjugate.det ≠ 0)
    (h₂ : (!![1, 1; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ).det ≠ 0) (f : UpperHalfPlane → ℂ) :
    (f ∣[(2 : ℤ)] GeneralLinearGroup.map (Rat.castHom ℝ) (CuspForm.intMatrixToGL _ h₁))
      ∣[(2 : ℤ)] GeneralLinearGroup.map (Rat.castHom ℝ) (CuspForm.intMatrixToGL _ h₂) = f :=
  ModularForm.slash_two_adjugate_slash _ (by simp [Matrix.det_fin_two_of]) h₁ h₂ f
