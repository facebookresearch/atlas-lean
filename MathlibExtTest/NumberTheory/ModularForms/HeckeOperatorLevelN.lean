/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.HeckeOperatorLevelN

open Matrix MatrixGroups

#check @CuspForm.heckeTm
#check @CuspForm.heckeTq
#check @CuspForm.heckeTq_apply_eq_sum
#check @CuspForm.heckeT
#check @CuspForm.levelPart_mul_primeToPart

-- For `n = 1`, both parts are `1`.
example (N : ℕ) : CuspForm.levelPart N 1 = 1 ∧ CuspForm.primeToPart N 1 = 1 := by
  simp [CuspForm.levelPart, CuspForm.primeToPart]

-- `T_n` on weight-two cusp forms for `Γ₀(N)`, as a `ℂ`-linear map.
example (N : ℕ) [NeZero N] (n : ℕ) (hn : n ≠ 0)
    (f g : CuspForm ((CongruenceSubgroup.Gamma0 N).map (SpecialLinearGroup.mapGL ℝ)) 2) :
    CuspForm.heckeT N (CongruenceSubgroup.Gamma1_in_Gamma0 N) n hn (f + g) =
      CuspForm.heckeT N (CongruenceSubgroup.Gamma1_in_Gamma0 N) n hn f +
        CuspForm.heckeT N (CongruenceSubgroup.Gamma1_in_Gamma0 N) n hn g :=
  map_add _ f g
