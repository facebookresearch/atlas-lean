/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OneModFiveAtomicFactorizationProfiles

open MetaMathlibExt

example : ∃ a : oneModFiveMonoid, a.val = 81 ∧ Irreducible a := by
  have h := (one_mod_five_atomic_factorization_profiles [16, 81]).2.1.mpr (Or.inl rfl)
  exact h.2.2 81 (by simp)
