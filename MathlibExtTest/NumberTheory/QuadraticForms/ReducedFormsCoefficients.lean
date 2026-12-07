/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.ReducedFormsCoefficients

/-! Tests for `MathlibExt.NumberTheory.QuadraticForms.ReducedFormsCoefficients`. -/

open MetaMathlibExt

namespace ReducedFormsCoefficientsTest

#check @reducedFormsCoeffs_eq_nu

/-- The identity `b_n = ν_D(n)` for every `n ≥ 1` determines the series: the coefficients of
`B(s)` and of `ζ_K(s)/ζ(2s)` agree away from `n = 0`. -/
example {D : ℤ} (hD : IsFundamentalDiscriminant D) (h4 : D < -4) :
    ∀ n : ℕ, n ≠ 0 → reducedFormsCoeffs (reducedFormsOfDiscriminant D) n =
      (AbsMoebiusKronecker.nu D n : ℝ) :=
  fun _ hn => reducedFormsCoeffs_eq_nu hD h4 (Nat.pos_of_ne_zero hn)

/-- At `n = 0` the coefficient vanishes, as `ν_D(0) = 0` does. -/
example {D : ℤ} :
    reducedFormsCoeffs (reducedFormsOfDiscriminant D) 0 = (AbsMoebiusKronecker.nu D 0 : ℝ) := by
  rw [reducedFormsCoeffs_zero, ArithmeticFunction.map_zero, Int.cast_zero]

end ReducedFormsCoefficientsTest
