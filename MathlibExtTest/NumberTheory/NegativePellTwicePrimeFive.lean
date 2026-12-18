/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NegativePellTwicePrimeFive

open MetaMathlibExt

example : ∃ x y : ℤ, x^2-26*y^2 = -1 := by
  simpa using negative_pell_twice_prime_five_mod_eight (p := 13) (by decide) (by decide)
