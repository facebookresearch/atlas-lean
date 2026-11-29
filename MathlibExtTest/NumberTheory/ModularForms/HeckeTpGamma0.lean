/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.HeckeTpGamma0

open Matrix MatrixGroups CongruenceSubgroup Pointwise

#check @CongruenceSubgroup.mem_doubleCoset_diag_iff
#check @CuspForm.doubleCoset_diag_eq_iUnion
#check @CuspForm.doubleCosetMap_diag_eq_heckeTLin
#check @CuspForm.heckeT_one
#check @CuspForm.IsNormalizedCommonEigenfunction

-- Shimura's `T_2` on weight-two cusp forms for `Γ₀(3)` is main's `heckeTLin`.
example (f : CuspForm (Gamma0 3) 2) :
    CuspForm.heckeT 3 (Gamma1_in_Gamma0 3) 2 two_ne_zero f =
      CuspForm.heckeTLin 2 Nat.prime_two (by decide) f :=
  CuspForm.heckeT_Gamma0_eq_heckeTLin Nat.prime_two (by decide) f

-- `diag(1, 5)` itself lies in `Γ₀(7) diag(1, 5) Γ₀(7)`: determinant `5`, lower left entry `0`.
example : (!![1, 0; 0, 5] : Matrix (Fin 2) (Fin 2) ℤ) ∈
    intSet (Gamma0 7) * ({!![1, 0; 0, ((5 : ℕ) : ℤ)]} : Set (Matrix (Fin 2) (Fin 2) ℤ)) *
      intSet (Gamma0 7) := by
  rw [mem_doubleCoset_diag_iff (by decide : Nat.Prime 5) (by decide)]
  simp [Matrix.det_fin_two_of]

-- `IsNormalizedCommonEigenfunction` is `a₁ = 1` together with `T_n f = aₙ • f` for every `n ≥ 1`,
-- with `aₙ` the coefficients of `qExpansion 1 f`.
example (N : ℕ) [NeZero N] {k : ℤ} (f : CuspForm ((Gamma0 N).map (SpecialLinearGroup.mapGL ℝ)) k) :
    CuspForm.IsNormalizedCommonEigenfunction N (Gamma1_in_Gamma0 N) f ↔
      (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        ∀ (n : ℕ) (hn : n ≠ 0), CuspForm.heckeT N (Gamma1_in_Gamma0 N) n hn f =
          (UpperHalfPlane.qExpansion 1 f).coeff n • f :=
  Iff.rfl

-- `T_1` is the identity.
example (N : ℕ) [NeZero N] {k : ℤ} (f : CuspForm ((Gamma0 N).map (SpecialLinearGroup.mapGL ℝ)) k) :
    CuspForm.heckeT N (Gamma1_in_Gamma0 N) 1 one_ne_zero f = f :=
  CuspForm.heckeT_one N (Gamma1_in_Gamma0 N) f
