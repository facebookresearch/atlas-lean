/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PPrimaryModulesFinitePGroup

#check @IsPGroup.eq_zero_of_forall_smul_eq_self_imp_eq_zero
#check @IsPGroup.eq_zero_of_closure_smul_sub_eq_top

-- A group of order `2` acting on a `2`-primary group without nonzero fixed points acts on the
-- zero group only.
example {A : Type} [AddCommGroup A] [DistribMulAction (Multiplicative (ZMod 2)) A]
    (hprim : ∀ a : A, ∃ n : ℕ, 2 ^ n • a = 0)
    (hfix : ∀ a : A, (∀ g : Multiplicative (ZMod 2), g • a = a) → a = 0) (a : A) : a = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine IsPGroup.eq_zero_of_forall_smul_eq_self_imp_eq_zero (p := 2) ?_ hprim hfix a
  exact IsPGroup.of_card (n := 1) (by simp)
