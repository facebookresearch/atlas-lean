/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.OesterleClosingPrimeTerms

/-! Tests for `MathlibExt.NumberTheory.QuadraticForms.OesterleClosingPrimeTerms`. -/

open Real

namespace OesterleClosingPrimeTermsTest

#check @MetaMathlibExt.OesterleClosing.prod_div_log_le
#check @MetaMathlibExt.OesterleClosing.sum_div_log_le

/-- The product bound for `P = {2}` and `h = 1`: with `log d ≥ λ > 0`,
`(log d)⁻¹ (1 - 2^{-1/4})^{-2} λ ≤ 2A`. -/
example {d lam : ℝ} (hlam : 0 < lam) (hd : lam * (1 : ℕ) ≤ log d) :
    (log d)⁻¹ * (∏ p ∈ ({2} : Finset ℕ), ((1 - (p : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2)⁻¹) * lam ≤
      2 * ∏ p ∈ Finset.range 137 with p.Prime, ((1 - (p : ℝ) ^ (-(1 / 4) : ℝ)) ^ 2)⁻¹ :=
  (MetaMathlibExt.OesterleClosing.prod_div_log_le le_rfl hlam (by simp [Nat.prime_two])
    (by norm_num) hd).2

end OesterleClosingPrimeTermsTest
