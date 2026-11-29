/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.Padics.Factorial

/-! Tests for `p ^ k ∣ (p k)!`, for every `p > 0` (a prime, and the composite `4`), and for
`pⁿ/n! ∈ ℤ_[p]` (for every prime `p`, and for `p = 2`, `n = 4`). -/

-- `p ^ k ∣ (p k)!` for a prime `p`, and for `p = 4`: `4 ^ 2 = 16` divides `8! = 40320`.
example (p : ℕ) [Fact p.Prime] (k : ℕ) : p ^ k ∣ (p * k).factorial :=
  Nat.pow_dvd_factorial_mul (Fact.out : p.Prime).pos k

example : 4 ^ 2 ∣ (4 * 2).factorial := Nat.pow_dvd_factorial_mul (by norm_num) 2

-- `pⁿ/n! ∈ ℤ_[p]`: `e · n! = pⁿ` for some `e ∈ ℤ_[p]`; for `p = 2`, `n = 4`, `e = 2/3`.
example (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ∃ e : ℤ_[p], (e : ℚ_[p]) * (n.factorial : ℚ_[p]) = (p : ℚ_[p]) ^ n :=
  PadicInt.exists_mul_factorial_eq_pow p n

example : ∃ e : ℤ_[2], (e : ℚ_[2]) * ((Nat.factorial 4 : ℕ) : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) ^ 4 :=
  PadicInt.exists_mul_factorial_eq_pow 2 4
