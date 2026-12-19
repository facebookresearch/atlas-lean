/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CollisionFreeThinningFactorization
import Mathlib.Tactic

/-! # Recovering crowded bucket sizes from random key thinning

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, dictionary hashing and collisions, pp. 66–67. Vadhan studies dictionary addresses and collisions. The thinning experiment, factorization and its invisible loads are proved here. -/

open MathlibExt.Combinatorics.CollisionFreeThinningFactorization
namespace CollisionFreeThinningFactorizationTest
example : (bucket 3).eval (1/2)=1/2 := by norm_num [bucket]
end CollisionFreeThinningFactorizationTest
