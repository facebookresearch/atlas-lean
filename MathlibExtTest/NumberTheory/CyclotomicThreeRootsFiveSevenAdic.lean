/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CyclotomicThreeRootsFiveSevenAdic

open MetaMathlibExt

example : letI : Fact (Nat.Prime 5) := ⟨by decide⟩; ¬ ∃ x : ℤ_[5], x ^ 2 + x + 1 = 0 := by
  rintro ⟨x, hx⟩
  exact cyclotomic_three_roots_five_seven_adic.1 x hx
