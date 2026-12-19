/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AutomorphismsFixingOnlyIdentityClass

/-!
# A nonsoluble group with no characteristic nonidentity conjugacy class

Extract a counterexample for the full automorphism group, even though the refuted statement
quantifies over arbitrary subgroups of automorphisms.
-/

open MathlibExt.GroupTheory.AutomorphismsFixingOnlyIdentityClassKourovka3Problem51Wanted

example : ∃ (G : Type) (_ : Group G), Finite G ∧
    FixesOnlyIdentityClass (⊤ : Subgroup (MulAut G)) ∧ ¬ Group.IsSolvable G := by
  classical
  by_contra h
  apply solubleIfAutomorphismsFixOnlyIdentityClass_refuted
  intro G _ _ Φ hΦ
  by_contra hn
  apply h
  refine ⟨G, inferInstance, inferInstance, ?_, hn⟩
  intro g hg
  obtain ⟨φ, _, hφ⟩ := hΦ g hg
  exact ⟨φ, Subgroup.mem_top φ, hφ⟩
