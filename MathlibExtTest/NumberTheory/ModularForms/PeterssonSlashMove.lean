/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ModularForms.PeterssonSlashMove

/-! Tests for `MathlibExt.NumberTheory.ModularForms.PeterssonSlashMove`. -/

open MeasureTheory UpperHalfPlane CongruenceSubgroup ModularForm
open scoped MatrixGroups

namespace MathlibExtTest.PeterssonSlashMove

-- The move for `A = diag(p, 1)`, whose adjugate is `diag(1, p)`.
example {N p : ℕ} [NeZero N] (hp : p.Prime) (hpN : ¬ p ∣ N)
    (f g : CuspForm (Gamma0 N) 2) (h₁ : (!![(p : ℤ), 0; 0, 1]).det ≠ 0)
    (h₂ : (!![(p : ℤ), 0; 0, 1]).adjugate.det ≠ 0) :
    ∫ τ in gammaFundamentalSet (Gamma0 N ⊓ (CongruenceSubgroup.Gamma (p ^ 2)).adjoinNegOne),
        petersson 2 (⇑f ∣[(2 : ℤ)] Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)
          (CuspForm.intMatrixToGL !![(p : ℤ), 0; 0, 1] h₁)) ⇑g τ =
      ∫ τ in gammaFundamentalSet (Gamma0 N ⊓ (CongruenceSubgroup.Gamma (p ^ 2)).adjoinNegOne),
        petersson 2 ⇑f (⇑g ∣[(2 : ℤ)] Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)
          (CuspForm.intMatrixToGL (!![(p : ℤ), 0; 0, 1]).adjugate h₂)) τ :=
  CuspForm.setIntegral_petersson_slash_eq_adjugate hp hpN (by simp)
    (by simp [Matrix.det_fin_two_of]) h₁ h₂ f g

-- The image in `GL(2, ℝ)` of an integral matrix of determinant `p` has determinant `p`.
example (p : ℕ) (h : (!![(p : ℤ), 0; 0, 1]).det ≠ 0) :
    (Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)
      (CuspForm.intMatrixToGL !![(p : ℤ), 0; 0, 1] h)) : ℝ) = p := by
  rw [CuspForm.det_map_intMatrixToGL]
  simp [Matrix.det_fin_two_of]

-- `adj(A) δ = γ adj(A)` from `A γ = δ A`.
example {p : ℕ} {A : Matrix (Fin 2) (Fin 2) ℤ} (hp0 : p ≠ 0) (hdet : A.det = p)
    {γ δ : SL(2, ℤ)}
    (e : A * (γ : Matrix (Fin 2) (Fin 2) ℤ) = (δ : Matrix (Fin 2) (Fin 2) ℤ) * A) :
    A.adjugate * (δ : Matrix (Fin 2) (Fin 2) ℤ) = (γ : Matrix (Fin 2) (Fin 2) ℤ) * A.adjugate :=
  CuspForm.adjugate_mul_eq_of_mul_eq hp0 hdet e

-- Slashing both factors of the weight-2 Petersson product by `b` with `det b > 0` moves the point.
example {b : Matrix.GeneralLinearGroup (Fin 2) ℝ}
    (hb : (0 : ℝ) < (Matrix.GeneralLinearGroup.det b : ℝ)) (F G : ℍ → ℂ) (τ : ℍ) :
    petersson 2 (F ∣[(2 : ℤ)] b) (G ∣[(2 : ℤ)] b) τ = petersson 2 F G (b • τ) :=
  UpperHalfPlane.petersson_slash_of_det_pos hb F G τ

end MathlibExtTest.PeterssonSlashMove
