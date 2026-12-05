/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SimpleModulesProPGroup

#check @ProPGroup.discrete_eq_zero_of_forall_smul_eq_self_imp_eq_zero
#check @ProPGroup.smul_eq_self_and_nonempty_addEquiv_of_simple

-- A finite `2`-group with the discrete topology is a pro-`2` group, so a `2`-primary module over
-- it with no nonzero invariant element is zero.
example {A : Type} [AddCommGroup A] [DistribMulAction (Multiplicative (ZMod 2)) A]
    (hprim : ∀ a : A, ∃ n : ℕ, 2 ^ n • a = 0)
    (hfix : ∀ a : A, (∀ g : Multiplicative (ZMod 2), g • a = a) → a = 0) (a : A) : a = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  have : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  have h2 : IsPGroup 2 (Multiplicative (ZMod 2)) := IsPGroup.of_card (n := 1) (by simp)
  refine ProPGroup.discrete_eq_zero_of_forall_smul_eq_self_imp_eq_zero (p := 2)
    (fun U => h2.to_quotient (U : Subgroup _)) (fun b => isOpen_discrete _) hprim hfix a
