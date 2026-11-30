/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.Gamma0PrimeCosets

open Matrix.SpecialLinearGroup ModularGroup
open scoped MatrixGroups

#check @CongruenceSubgroup.existsUnique_mul_inv_mem_Gamma0_prime

/-- The statement at `p = 2` and `γ = 1`: exactly one of `1`, `S` and `S T` represents the coset
of the identity. -/
example : ∃! (i : Option (ZMod 2)),
    (1 : SL(2, ℤ)) * (i.elim 1 fun k => S * T ^ (k.val : ℤ))⁻¹ ∈ CongruenceSubgroup.Gamma0 2 :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  CongruenceSubgroup.existsUnique_mul_inv_mem_Gamma0_prime 2 1
