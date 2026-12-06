/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.SplitPrimeClassNumberBound

/-!
# Tests for the split-prime bound on the class number
-/

@[expose] public section

open MetaMathlibExt

#check @natAbs_le_four_mul_pow_gaussClassNumber_of_neg_of_emod_four_of_prime_of_kroneckerSym_eq_one

/-- $\left(\frac{-23}{2}\right) = 1$, since $-23 \equiv 1 \pmod 8$. -/
theorem kroneckerSym_neg_twentyThree_two : kroneckerSym (-23) 2 = 1 := by
  rw [kroneckerSym_prime _ _ Nat.prime_two]
  decide

/-- At $D = -23$ and $p = 2$: $23 \le 4 \cdot 2^{h(-23)}$. -/
example : (-23 : ℤ).natAbs ≤ 4 * 2 ^ gaussClassNumber (-23) :=
  natAbs_le_four_mul_pow_gaussClassNumber_of_neg_of_emod_four_of_prime_of_kroneckerSym_eq_one
    (by norm_num) (by decide) Nat.prime_two kroneckerSym_neg_twentyThree_two

/-- $\left(\frac{-20}{3}\right) = 1$, since $-20 \equiv 1 \pmod 3$. -/
theorem kroneckerSym_neg_twenty_three : kroneckerSym (-20) 3 = 1 := by
  have := Fact.mk Nat.prime_three
  rw [kroneckerSym_prime _ _ Nat.prime_three]
  simp only [kroneckerAtPrime, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, Nat.prime_three,
    ↓reduceDIte]
  rw [legendreSym.mod]
  norm_num

/-- At $D = -20$ and $p = 3$: $20 \le 4 \cdot 3^{h(-20)}$. -/
example : (-20 : ℤ).natAbs ≤ 4 * 3 ^ gaussClassNumber (-20) :=
  natAbs_le_four_mul_pow_gaussClassNumber_of_neg_of_emod_four_of_prime_of_kroneckerSym_eq_one
    (by norm_num) (by decide) Nat.prime_three kroneckerSym_neg_twenty_three

#print axioms
  natAbs_le_four_mul_pow_gaussClassNumber_of_neg_of_emod_four_of_prime_of_kroneckerSym_eq_one

/-- At $D = -23$, $p = 2$ and $k = 3$: some $b$ has $b^2 \equiv -23 \pmod{32}$. -/
example : ∃ b : ℤ, 4 * ((2 : ℕ) : ℤ) ^ 3 ∣ b ^ 2 - (-23) :=
  exists_four_mul_pow_dvd_sq_sub_of_kroneckerSym_eq_one (by decide) Nat.prime_two
    kroneckerSym_neg_twentyThree_two 3

/-- At $D = -20$, $p = 3$ and $k = 2$: some $b$ has $b^2 \equiv -20 \pmod{36}$. -/
example : ∃ b : ℤ, 4 * ((3 : ℕ) : ℤ) ^ 2 ∣ b ^ 2 - (-20) :=
  exists_four_mul_pow_dvd_sq_sub_of_kroneckerSym_eq_one (by decide) Nat.prime_three
    kroneckerSym_neg_twenty_three 2

#print axioms exists_four_mul_pow_dvd_sq_sub_of_kroneckerSym_eq_one
