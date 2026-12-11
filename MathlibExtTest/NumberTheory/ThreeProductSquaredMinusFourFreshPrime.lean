/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThreeProductSquaredMinusFourFreshPrime

open MetaMathlibExt

example : ∃ q : ℕ, q.Prime ∧ q ∣ 359 ∧ q % 12 = 11 ∧ q ≠ 11 := by
  have H := three_product_squared_minus_four_fresh_prime {11} (by simp) (fun p hp ↦ by
    simp only [Finset.mem_singleton] at hp; subst p; decide)
  simpa using H.2
