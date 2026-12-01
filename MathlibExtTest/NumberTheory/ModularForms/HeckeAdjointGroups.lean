/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.HeckeAdjointGroups

open Matrix MatrixGroups CongruenceSubgroup

#check @CongruenceSubgroup.mem_conjGL_inv_iff
#check @CongruenceSubgroup.neg_one_mem_conjGL
#check @CongruenceSubgroup.exists_Gamma0_mul_eq
#check @CongruenceSubgroup.conjGL_inv_le_Gamma0
#check @CongruenceSubgroup.le_conjGL_inv

-- `±Γ(6)` is normal and of finite index, and contains `-1`.
example : ((Gamma 6).adjoinNegOne).Normal := inferInstance
example : ((Gamma 6).adjoinNegOne).FiniteIndex := inferInstance
example : (-1 : SL(2, ℤ)) ∈ (Gamma 6).adjoinNegOne := (Gamma 6).neg_one_mem_adjoinNegOne

namespace MathlibExtTest.HeckeAdjointGroups

-- `!![1, 1; 0, 2]` in `GL(2, ℚ)`, and its matrix.
noncomputable abbrev g₁₂ : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 2] (by simp [Matrix.det_fin_two_of])

theorem val_g₁₂ : (g₁₂ : Matrix (Fin 2) (Fin 2) ℚ) =
    (!![1, 1; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ) := by
  rw [GeneralLinearGroup.val_mkOfDetNeZero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

-- For `p = 2`, `N = 3` and `A = !![1, 1; 0, 2]`, the conjugate of `Γ₀(3) ⊓ ±Γ(2)` by `A` lies in
-- `Γ₀(3)` and contains `Γ₀(3) ⊓ ±Γ(4)`.
example : conjGL (Gamma0 3 ⊓ (Gamma 2).adjoinNegOne)
    (GeneralLinearGroup.map (Rat.castHom ℝ) g₁₂)⁻¹ ≤ Gamma0 3 :=
  conjGL_inv_le_Gamma0 val_g₁₂ (by simp) (by simp [Matrix.det_fin_two_of]) Nat.prime_two
    (by decide)

example : Gamma0 3 ⊓ (Gamma (2 ^ 2)).adjoinNegOne ≤
    conjGL (Gamma0 3 ⊓ (Gamma 2).adjoinNegOne) (GeneralLinearGroup.map (Rat.castHom ℝ) g₁₂)⁻¹ :=
  le_conjGL_inv val_g₁₂ (by simp) (by simp [Matrix.det_fin_two_of]) Nat.prime_two (by decide)

-- Membership in the conjugate is the integral relation `A γ = δ A`.
example (δ : SL(2, ℤ)) :
    δ ∈ conjGL (Gamma0 3 ⊓ (Gamma 2).adjoinNegOne)
        (GeneralLinearGroup.map (Rat.castHom ℝ) g₁₂)⁻¹ ↔
      ∃ γ ∈ Gamma0 3 ⊓ (Gamma 2).adjoinNegOne,
        !![1, 1; 0, 2] * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
          (δ : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 1; 0, 2] :=
  mem_conjGL_inv_iff val_g₁₂

end MathlibExtTest.HeckeAdjointGroups

-- The conjugate contains `-1`.
example (g : GL (Fin 2) ℝ) : (-1 : SL(2, ℤ)) ∈ conjGL (Gamma0 3 ⊓ (Gamma 2).adjoinNegOne) g :=
  neg_one_mem_conjGL
    (Subgroup.mem_inf.2 ⟨Gamma0_mem.2 (by simp), (Gamma 2).neg_one_mem_adjoinNegOne⟩) g
