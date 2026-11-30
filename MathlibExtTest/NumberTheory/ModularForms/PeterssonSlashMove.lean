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

end MathlibExtTest.PeterssonSlashMove
