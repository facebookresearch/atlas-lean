/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.TwistedFactorEulerProduct

/-! Tests for `MathlibExt.NumberTheory.LSeries.TwistedFactorEulerProduct`. -/

open MetaMathlibExt

namespace TwistedFactorEulerProductTest

#check @twistedFactorCoeff_eulerProduct

-- The twisted factor series of a bounded `γ` converges absolutely for `Re s > 3/2`.
example {D : ℤ} (hD : D ≠ -1) (γ : ℕ →*₀ ℂ) (hγ : ∀ n, ‖γ n‖ ≤ 1) :
    LSeriesSummable (twistedFactorCoeff D γ) 2 :=
  ((twistedFactorCoeff_eulerProduct hD γ hγ).2.2 2 (by norm_num)).1

-- `χ_D(p^k) = χ_D(p)^k`, now public.
example {D : ℤ} (hD : D ≠ -1) (p k : ℕ) : kroneckerSym D (p ^ k) = kroneckerSym D p ^ k :=
  AbsMoebiusKronecker.kroneckerSym_pow hD p k

-- `|χ_D(n)| ≤ 1` for `n ≠ 0`, now public.
example {D : ℤ} (hD : D ≠ -1) : |kroneckerSym D 6| ≤ 1 :=
  AbsMoebiusKronecker.abs_kroneckerSym_le_one D hD (by norm_num)

-- `χ_D(p) ∈ {0, 1, -1}` at a prime, now public.
example (D : ℤ) : kroneckerSym D 3 = 0 ∨ kroneckerSym D 3 = 1 ∨ kroneckerSym D 3 = -1 :=
  AbsMoebiusKronecker.kroneckerSym_prime_values D Nat.prime_three

-- The local power series at the prime `2`.
example {D : ℤ} (hD : D ≠ -1) (γ : ℕ →*₀ ℂ) (hγ : ∀ n, ‖γ n‖ ≤ 1) :
    PowerSeries.mk (fun k => twistedFactorCoeff D γ (2 ^ k)) =
      (1 + PowerSeries.C (γ 2 * (√((2 : ℕ) : ℝ) : ℂ)) * PowerSeries.X) *
        PowerSeries.mk (fun k => ((kroneckerSym D 2 : ℂ) * (γ 2 * (√((2 : ℕ) : ℝ) : ℂ))) ^ k) :=
  (twistedFactorCoeff_eulerProduct hD γ hγ).2.1 2 Nat.prime_two

-- With `|γ(p)| ≤ 1` only at the primes, as in condition (C1), the series still converges
-- absolutely for `Re s > 3/2`.
example {D : ℤ} (hD : D ≠ -1) (γ : ℕ →*₀ ℂ) (hγ : ∀ p : ℕ, p.Prime → ‖γ p‖ ≤ 1) :
    LSeriesSummable (twistedFactorCoeff D γ) 2 :=
  ((twistedFactorCoeff_eulerProduct_of_prime hD γ hγ).2.2 2 (by norm_num)).1

end TwistedFactorEulerProductTest
