/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SqrtTwoScaledLocalBasisGoodPrimes

open MetaMathlibExt
open scoped Matrix

example {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (t : K) (ht : t ^ 2 = 2) : Algebra.discr ℚ ![(1 / 3 : K), 2 * t] = 32 / 9 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact (sqrt_two_scaled_local_basis_good_primes hK t ht 5 (by decide) (by decide)).2.1
