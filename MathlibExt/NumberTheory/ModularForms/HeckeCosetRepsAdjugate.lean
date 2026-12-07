/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.FrickeGamma0
public import MathlibExt.NumberTheory.ModularForms.HeckeTpGamma0

/-!
# Adjugates of the coset representatives of `T_p` on `Γ₀(N)`

Main's representatives of the right cosets of `Γ₀(N)` in `Γ₀(N) diag(1, p) Γ₀(N)`
(`CuspForm.heckeCosetReps`, with `CuspForm.val_heckeUpperMatrix_eq_map` and
`CuspForm.val_heckeDiagMatrix_eq_map` as integer matrices) are `diag(p, 1)` and `!![1, j; 0, p]`.
Their adjugates are `adj !![1, j; 0, p] = !![1, -j; 0, 1] * diag(p, 1)`
(`Matrix.adjugate_fin_two_of_one_zero_eq_mul`) and `adj diag(p, 1) = diag(1, p)` (Mathlib's
`Matrix.adjugate_fin_two_of`). For a prime `p` not dividing `N`, `diag(p, 1)` lies in
`Γ₀(N) diag(1, p) Γ₀(N)` (`CongruenceSubgroup.mem_doubleCoset_diag_iff` with
`CongruenceSubgroup.mem_intSet_mul_iff`). In weight `2`, slashing by `adj A` and then by `A` is
the identity for an integral `A` of positive determinant (`ModularForm.slash_two_adjugate_slash`),
as `adj(A) A` is a positive scalar (Mathlib's `Matrix.adjugate_mul` and
`ModularForm.slash_scalar_natCast`).

These identities match the slash by `p α⁻¹ = adj α` with the slash by the representatives, as in a
proof of the self-adjointness of the Hecke operators `T_p`, `p ∤ N`, for the Petersson product on
cusp forms for `Γ₀(N)`.
-/

@[expose] public section

set_option autoImplicit false

open Matrix MatrixGroups ModularForm

namespace Matrix

-- `adj !![1, j; 0, p] = !![1, -j; 0, 1] * diag(p, 1)`.
theorem adjugate_fin_two_of_one_zero_eq_mul {R : Type*} [CommRing R] (p j : R) :
    (!![1, j; 0, p]).adjugate = !![1, -j; 0, 1] * !![p, 0; 0, 1] := by
  rw [adjugate_fin_two_of]
  ext i k
  fin_cases i <;> fin_cases k <;> simp

end Matrix

namespace ModularForm

-- In weight `2`, slashing by `adj A` and then by `A` is the identity, for an integral `A` with
-- `det A > 0`: `adj(A) A = det(A) • 1` (`Matrix.adjugate_mul`) is a positive scalar, which acts in
-- weight `2` by `det(A) ^ 0 = 1` (`ModularForm.slash_scalar_natCast`).
theorem slash_two_adjugate_slash (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : 0 < A.det)
    (h₁ : A.adjugate.det ≠ 0) (h₂ : A.det ≠ 0) (f : UpperHalfPlane → ℂ) :
    (f ∣[(2 : ℤ)] GeneralLinearGroup.map (Rat.castHom ℝ) (CuspForm.intMatrixToGL A.adjugate h₁))
      ∣[(2 : ℤ)] GeneralLinearGroup.map (Rat.castHom ℝ) (CuspForm.intMatrixToGL A h₂) = f := by
  have hN : ((A.det.toNat : ℕ) : ℝ) ≠ 0 := by
    have : A.det.toNat ≠ 0 := by omega
    exact_mod_cast this
  have hcast : ((A.det.toNat : ℕ) : ℝ) = (A.det : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hA.le
  have hm : A.adjugate.map (Int.cast : ℤ → ℚ) * A.map (Int.cast : ℤ → ℚ) =
      (A.adjugate * A).map (Int.cast : ℤ → ℚ) :=
    (Matrix.map_mul (f := Int.castRingHom ℚ)).symm
  have hg : GeneralLinearGroup.map (Rat.castHom ℝ)
      (CuspForm.intMatrixToGL A.adjugate h₁ * CuspForm.intMatrixToGL A h₂) =
      GeneralLinearGroup.scalar (Fin 2) (Units.mk0 ((A.det.toNat : ℕ) : ℝ) hN) := by
    ext i k
    rw [GeneralLinearGroup.map_apply, Units.val_mul]
    simp only [CuspForm.intMatrixToGL, GeneralLinearGroup.val_mkOfDetNeZero]
    rw [hm, Matrix.adjugate_mul]
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    fin_cases i <;> fin_cases k <;> simp [hcast] <;> rfl
  rw [← SlashAction.slash_mul, ← map_mul, hg, slash_scalar_natCast]
  simp

end ModularForm
