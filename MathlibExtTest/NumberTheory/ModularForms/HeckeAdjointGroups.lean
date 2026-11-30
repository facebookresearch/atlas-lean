/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.HeckeAdjointGroups

open Matrix MatrixGroups CongruenceSubgroup

#check @CongruenceSubgroup.pmGamma
#check @CongruenceSubgroup.mem_pmGamma
#check @CongruenceSubgroup.neg_one_mem_pmGamma
#check @CongruenceSubgroup.conjByIntMatrix
#check @CongruenceSubgroup.mem_conjByIntMatrix
#check @CongruenceSubgroup.neg_one_mem_conjByIntMatrix
#check @CongruenceSubgroup.exists_Gamma0_mul_eq
#check @CongruenceSubgroup.conjByIntMatrix_le_Gamma0
#check @CongruenceSubgroup.le_conjByIntMatrix

-- `±Γ(6)` is normal and of finite index, and contains `-1`.
example : (pmGamma 6).Normal := inferInstance
example : (pmGamma 6).FiniteIndex := inferInstance
example : (-1 : SL(2, ℤ)) ∈ pmGamma 6 := neg_one_mem_pmGamma 6

-- For `p = 2`, `N = 3` and `A = !![1, 1; 0, 2]`, the conjugate of `Γ₀(3) ⊓ ±Γ(2)` by `A` lies in
-- `Γ₀(3)` and contains `Γ₀(3) ⊓ ±Γ(4)`.
example : conjByIntMatrix !![1, 1; 0, 2] (Gamma0 3 ⊓ pmGamma 2) ≤ Gamma0 3 :=
  conjByIntMatrix_le_Gamma0 (by simp) (by simp [Matrix.det_fin_two_of]) Nat.prime_two (by decide)

example : Gamma0 3 ⊓ pmGamma (2 ^ 2) ≤ conjByIntMatrix !![1, 1; 0, 2] (Gamma0 3 ⊓ pmGamma 2) :=
  le_conjByIntMatrix (by simp) (by simp [Matrix.det_fin_two_of]) Nat.prime_two (by decide)

-- The conjugate contains `-1`.
example : (-1 : SL(2, ℤ)) ∈ conjByIntMatrix !![2, 0; 0, 1] (Gamma0 3 ⊓ pmGamma 2) :=
  neg_one_mem_conjByIntMatrix (Subgroup.mem_inf.2 ⟨Gamma0_mem.2 (by simp), neg_one_mem_pmGamma 2⟩)
