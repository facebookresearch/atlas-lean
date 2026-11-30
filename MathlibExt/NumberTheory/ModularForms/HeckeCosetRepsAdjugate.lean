/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.HeckeTpGamma0

/-!
# Adjugates of the coset representatives of `T_p` on `Γ₀(N)`

Main's representatives of the right cosets of `Γ₀(N)` in `Γ₀(N) diag(1, p) Γ₀(N)`
(`CuspForm.heckeCosetReps`, with `CuspForm.val_heckeUpperMatrix_eq_map` and
`CuspForm.val_heckeDiagMatrix_eq_map` as integer matrices) are `diag(p, 1)` and `!![1, j; 0, p]`.
Their adjugates are
`adj !![1, j; 0, p] = !![1, -j; 0, 1] * diag(p, 1)` (`CuspForm.adjugate_upper`) and
`adj diag(p, 1) = diag(1, p)` (`CuspForm.adjugate_diag`). For a prime `p` not dividing `N`,
`diag(p, 1) γ' = γ diag(1, p)` for some `γ, γ' ∈ Γ₀(N)` (`CuspForm.exists_diag_mul_eq_mul_diag`),
and in weight `2` slashing by `adj A` and then by `A` is the identity for an integral `A` of
positive determinant (`CuspForm.slash_two_adjugate_slash`), as `adj(A) A` is a positive scalar.

These identities match the slash by `p α⁻¹ = adj α` with the slash by the representatives, which
the self-adjointness of the Hecke operators `T_p`, `p ∤ N`, for the Petersson product on cusp forms
for `Γ₀(N)` uses (`CuspForm.petersson_heckeTLin`).
-/

@[expose] public section

set_option autoImplicit false

open Matrix MatrixGroups CongruenceSubgroup ModularForm

namespace CuspForm

-- `adj !![1, j; 0, p] = !![1, -j; 0, 1] * diag(p, 1)`.
theorem adjugate_upper (p j : ℤ) :
    (!![1, j; 0, p]).adjugate = !![1, -j; 0, 1] * !![p, 0; 0, 1] := by
  rw [Matrix.adjugate_fin_two]
  ext i k
  fin_cases i <;> fin_cases k <;> simp

-- `adj diag(p, 1) = diag(1, p)`.
theorem adjugate_diag (p : ℤ) : (!![p, 0; 0, 1]).adjugate = !![1, 0; 0, p] := by
  rw [Matrix.adjugate_fin_two]
  ext i k
  fin_cases i <;> fin_cases k <;> simp

-- For a prime `p` not dividing `N`, `diag(p, 1) γ' = γ diag(1, p)` with `γ, γ' ∈ Γ₀(N)`: from
-- `m p + n N = 1`, take `γ' = !![m, -n; N, p]` and `γ = !![p m, -n; N, 1]`.
theorem exists_diag_mul_eq_mul_diag {N p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N) :
    ∃ γ ∈ Gamma0 N, ∃ γ' ∈ Gamma0 N,
      !![(p : ℤ), 0; 0, 1] * (γ' : Matrix (Fin 2) (Fin 2) ℤ) =
        (γ : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 0; 0, (p : ℤ)] := by
  have hcop : IsCoprime (p : ℤ) N :=
    Int.isCoprime_iff_gcd_eq_one.2 (by
      rw [Int.gcd_natCast_natCast]
      exact (Nat.Prime.coprime_iff_not_dvd hp).2 hpN)
  obtain ⟨m, n, hmn⟩ := hcop
  let γ' : SL(2, ℤ) := ⟨!![m, -n; (N : ℤ), (p : ℤ)], by
    rw [Matrix.det_fin_two_of]; linear_combination hmn⟩
  let γ : SL(2, ℤ) := ⟨!![(p : ℤ) * m, -n; (N : ℤ), 1], by
    rw [Matrix.det_fin_two_of]; linear_combination hmn⟩
  refine ⟨γ, Gamma0_mem.2 (by simp [γ]), γ', Gamma0_mem.2 (by simp [γ']), ?_⟩
  simp only [γ, γ']
  ext i k
  fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

-- In weight `2`, slashing by `adj A` and then by `A` is the identity, for an integral `A` with
-- `det A > 0`: `adj(A) A = det(A) • 1` is a positive scalar, which acts trivially on `ℍ` with
-- automorphy factor `det(A)² · det(A)⁻² = 1`.
theorem slash_two_adjugate_slash (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : 0 < A.det)
    (h₁ : A.adjugate.det ≠ 0) (h₂ : A.det ≠ 0) (f : UpperHalfPlane → ℂ) :
    (f ∣[(2 : ℤ)] GeneralLinearGroup.map (Rat.castHom ℝ) (intMatrixToGL A.adjugate h₁))
      ∣[(2 : ℤ)] GeneralLinearGroup.map (Rat.castHom ℝ) (intMatrixToGL A h₂) = f := by
  rw [← SlashAction.slash_mul, ← map_mul]
  set g : GL (Fin 2) ℝ := GeneralLinearGroup.map (Rat.castHom ℝ)
    (intMatrixToGL A.adjugate h₁ * intMatrixToGL A h₂) with hg
  have hval : (g : Matrix (Fin 2) (Fin 2) ℝ) = !![(A.det : ℝ), 0; 0, (A.det : ℝ)] := by
    ext i k
    rw [hg, GeneralLinearGroup.map_apply, Units.val_mul]
    simp only [intMatrixToGL, GeneralLinearGroup.val_mkOfDetNeZero]
    fin_cases i <;> fin_cases k <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, Matrix.det_fin_two] <;>
      ring
  have hd : (0 : ℝ) < A.det := by exact_mod_cast hA
  have hdet : (GeneralLinearGroup.det g : ℝ) = (A.det : ℝ) ^ 2 := by
    rw [GeneralLinearGroup.val_det_apply, hval, Matrix.det_fin_two_of]
    ring
  have hdetpos : 0 < (GeneralLinearGroup.det g : ℝ) := by
    rw [hdet]
    positivity
  have hden : ∀ z : ℂ, UpperHalfPlane.denom g z = (A.det : ℂ) := by
    intro z
    simp [UpperHalfPlane.denom, hval]
  have hsmul : ∀ τ : UpperHalfPlane, g • τ = τ := by
    intro τ
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_smul_of_det_pos hdetpos, hden]
    have hd0 : (A.det : ℂ) ≠ 0 := by exact_mod_cast h₂
    simp [UpperHalfPlane.num, hval]
    field_simp
  have hσ : UpperHalfPlane.σ g = ContinuousAlgEquiv.refl ℝ ℂ := by
    rw [UpperHalfPlane.σ, ite_eq_left hdetpos]
  funext τ
  rw [ModularForm.slash_def]
  simp only [hσ, hsmul, hden, hdet]
  have hd0 : (A.det : ℂ) ≠ 0 := by exact_mod_cast h₂
  rw [abs_of_pos (by positivity)]
  simp
  field_simp

end CuspForm
