/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IntegralRootsOfTheStrassmannQuinticAtEveryPrime

open MetaMathlibExt PadicInt

example : Nat.card {x : ℤ_[3] // 1 + 3*x + x^2 + 3*x^5 = 0} = 0 := by
  simpa using (integral_roots_of_the_strassmann_quintic_at_every_prime 3).2.1
