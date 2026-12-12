/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.DoubleCosetOperatorWeightTwo

open CongruenceSubgroup
open scoped MatrixGroups ModularForm Pointwise

#check @CongruenceSubgroup.doubleCosetOperatorWeightTwo

-- For `α = 1` the double coset `Γ 1 Γ` is the single right coset `Γ 1`, and the operator is the
-- identity.
example (N : ℕ) (Γ : Subgroup SL(2, ℤ)) (hN : 0 < N) (hΓ1 : Gamma1 N ≤ Γ)
    (hΓ0 : Γ ≤ Gamma0 N) (f : CuspForm ↑Γ 2) :
    (doubleCosetOperatorWeightTwo N Γ 1 hN hΓ1 hΓ0 (by simp)).1 f = f := by
  ext τ
  rw [(doubleCosetOperatorWeightTwo N Γ 1 hN hΓ1 hΓ0 (by simp)).2 f {1}
    (by simp; exact coe_mul_coe (Γ.map (Matrix.SpecialLinearGroup.mapGL ℚ))) (by simp)]
  simp
