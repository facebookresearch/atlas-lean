/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.QuadraticZetaQuotientCoefficients

/-!
# Coefficients of `ζ_K(s)/ζ(2s)` for a quadratic field: API checks

The conjuncts of the main theorem, instantiated at small arguments.
-/

@[expose] public section

open ArithmeticFunction MetaMathlibExt MetaMathlibExt.QuadraticZetaQuotient

/-- `ν_D(1) = 1`, from multiplicativity. -/
example {D : ℤ} (hD : IsFundamentalDiscriminant D) : nu D 1 = 1 :=
  (quadraticZetaQuotient_coefficients hD).1.map_one

/-- `ν_D(p) = 1 + χ_D(p)` at a prime. -/
example {D : ℤ} (hD : IsFundamentalDiscriminant D) : nu D 3 = 1 + kroneckerSym D 3 := by
  have h := (quadraticZetaQuotient_coefficients hD).2.1 3 Nat.prime_three 1 le_rfl
  simpa using h

/-- `ν_D(n) ≥ 0`. -/
example {D : ℤ} (hD : IsFundamentalDiscriminant D) : 0 ≤ nu D 12 :=
  (quadraticZetaQuotient_coefficients hD).2.2.1 12

/-- The Euler product at `s = 2`. -/
example {D : ℤ} (hD : IsFundamentalDiscriminant D) :
    LSeries (fun n => (nu D n : ℂ)) 2 =
      ∏' p : Nat.Primes, (1 + ((p : ℕ) : ℂ) ^ (-(2 : ℂ))) /
        (1 - (kroneckerSym D p : ℂ) * ((p : ℕ) : ℂ) ^ (-(2 : ℂ))) :=
  (quadraticZetaQuotient_coefficients hD).2.2.2 2 (by norm_num)

#check @quadraticZetaQuotient_coefficients
