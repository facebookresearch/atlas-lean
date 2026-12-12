/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinAvoidedPrimeBounds
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt

-- Omitting 2 leaves 3 as the first allowed prime, so the upper bound is attained at n = 3.
example :
    (ArithmeticFunction.sigma 1 3 : ℝ) / 3 = 4 / 3 ∧
    (∏ _ : Fin 1, (3 : ℝ) / (3 - 1)) = 3 / 2 ∧
    (3 : ℝ) / Nat.totient 3 = 3 / 2 ∧
    (∏ ℓ ∈ (Finset.Icc 1 2).erase 1,
      (Nat.nth Nat.Prime (ℓ - 1) : ℝ) / (Nat.nth Nat.Prime (ℓ - 1) - 1)) = 3 / 2 := by
  have hσ : ArithmeticFunction.sigma 1 3 = 4 := by
    simpa [Finset.sum_range_succ] using
      (ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) Nat.prime_three)
  have hφ : Nat.totient 3 = 2 := Nat.totient_prime Nat.prime_three
  have hset : (Finset.Icc 1 2 : Finset ℕ).erase 1 = {2} := by decide
  norm_num [hσ, hφ, hset, Fintype.prod_unique, Nat.nth_prime_one_eq_three]

example : (3 : ℝ) / Nat.totient 3 ≤
    ∏ ℓ ∈ (Finset.Icc 1 2).erase 1,
      (Nat.nth Nat.Prime (ℓ - 1) : ℝ) / (Nat.nth Nat.Prime (ℓ - 1) - 1) := by
  have h := sigma_div_lt_totient_ratio_le_prod_primes 1 1 (by decide) (by decide)
    (fun _ => 3) (fun _ => 1) (by intro i j hij; exact ((Subsingleton.elim i j ▸ hij).false).elim)
    (fun _ => Nat.prime_three) (fun _ => by rw [Nat.nth_prime_zero_eq_two]; decide)
    (fun _ => by decide)
  simpa only [Fintype.prod_unique, pow_one, one_add_one_eq_two, Nat.cast_ofNat] using h.2.2

end MetaMathlibExt
