/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Conics.IntegralLocalGlobal

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

example : ∃ x y : ℤ_[11], 2 * x ^ 2 + 7 * y ^ 2 = 1 := by
  exact Rat.integral_local_global_counterexample.2.2 11
