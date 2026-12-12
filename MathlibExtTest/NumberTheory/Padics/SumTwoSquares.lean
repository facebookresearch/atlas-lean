/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Padics.SumTwoSquares

/-!
# Tests of sums of two squares in the $p$-adic integers

Instances of the three criteria: every element of $\mathbb{Z}_5$ is a sum of two squares, $3$ is
not a sum of two squares in $\mathbb{Z}_3$ but $9$ is, and in $\mathbb{Z}_2$ the number $2$ is a sum
of two squares while $-1$ is not.

Source: K. Conrad, *The local-global principle*, Theorems 2.3–2.5.
-/

namespace MathlibExtTest.NumberTheory.Padics.SumTwoSquares

open PadicInt

instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

example (t : ℤ_[5]) : ∃ x y : ℤ_[5], x ^ 2 + y ^ 2 = t :=
  exists_sq_add_sq_of_mod_four_eq_one (by decide) t

example : ¬ ∃ x y : ℤ_[3], x ^ 2 + y ^ 2 = (3 : ℕ) := by
  rw [exists_sq_add_sq_iff_even_valuation (by decide) (by simp), valuation_p]
  decide

example : ∃ x y : ℤ_[3], x ^ 2 + y ^ 2 = (3 : ℕ) ^ 2 := by
  rw [exists_sq_add_sq_iff_even_valuation (by decide) (by simp), valuation_pow, valuation_p]
  decide

example : ∃ x y : ℤ_[2], x ^ 2 + y ^ 2 = 2 ^ 1 * ((1 : ℤ_[2]ˣ) : ℤ_[2]) := by
  rw [exists_sq_add_sq_two_pow_mul_iff]
  simp

example : ¬ ∃ x y : ℤ_[2], x ^ 2 + y ^ 2 = 2 ^ 0 * ((-1 : ℤ_[2]ˣ) : ℤ_[2]) := by
  rw [exists_sq_add_sq_two_pow_mul_iff]
  simp only [Units.val_neg, Units.val_one, map_neg, map_one]
  decide

end MathlibExtTest.NumberTheory.Padics.SumTwoSquares
