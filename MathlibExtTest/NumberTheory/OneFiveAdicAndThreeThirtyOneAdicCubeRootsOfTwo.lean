/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OneFiveAdicAndThreeThirtyOneAdicCubeRootsOfTwo

open PadicInt MetaMathlibExt

example : letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ a : ℤ_[5], a ^ 3 = 2 ∧ toZModPow 5 a = 2178 := by
  obtain ⟨a,A,_,_,D⟩ := one_five_adic_and_three_thirty_one_adic_cube_roots_of_two.1
  exact ⟨a,(A a).mpr rfl,D⟩
