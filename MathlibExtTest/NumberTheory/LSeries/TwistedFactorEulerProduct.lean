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

end TwistedFactorEulerProductTest
