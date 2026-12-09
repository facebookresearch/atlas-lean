/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.CoprimalityDensityPrimePower

open Finset MetaMathlibExt

-- The normalized prime-power product equals one when there are no edge constraints.
example : (∏' p : Nat.Primes, (1 - 1 / ((p : ℕ) : ℝ)) ^ 2 *
    ∑' ν : Fin 2 → ℕ, (1 : ℝ) / ((p : ℕ) : ℝ) ^ (∑ i, ν i)) = 1 := by
  have h := coprimalityDensity_eq_prime_power_product (k := 2) le_rfl ∅ (by simp)
  simpa only [coprimalityDensity_empty, coprimalityIndicator_empty, Nat.cast_one] using h.symm
