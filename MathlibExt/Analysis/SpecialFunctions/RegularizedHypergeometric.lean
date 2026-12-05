/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Sums of regularized hypergeometric series

For finite multisets of complex numerator and denominator parameters `a,b`, the coefficients
are products of ascending Pochhammer polynomials divided by `n!` and the product of
`Gamma (bᵢ+n)`. When `a.card ≤ b.card`, the series has infinite convergence radius and sums to
`Complex.regularizedHGFun a b z` for every complex `z`.

Gamma and division retain Mathlib's totalized conventions at poles. Parameters need not avoid
non-positive integers; repetitions and empty parameter multisets are retained. The singleton
coefficient and summation formulas are specializations of these same definitions.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Complex

/-- **Coefficient of a regularized confluent hypergeometric series.** For `a,b∈ℂ` and `n∈ℕ`,
the coefficient with singleton numerator and denominator multisets is `(a)_n / [n!
Γ(b+n)]`, where `(a)_n` is the ascending Pochhammer polynomial evaluated at `a`. Division
and Gamma are totalized; no exclusion of Gamma poles is assumed. -/
theorem regularizedHGFunCoeff_singleton_eq (a b : ℂ) (n : ℕ) :
    regularizedHGFunCoeff ({a} : Multiset ℂ) ({b} : Multiset ℂ) n =
      (ascPochhammer ℂ n).eval a / ((n.factorial : ℂ) * Gamma (b + n)) := by
  simp [regularizedHGFunCoeff]

/-- **Global sum of a regularized hypergeometric series.** For finite complex parameter multisets
`a,b` with `a.card ≤ b.card` and every `z∈ℂ`, the series
`∑_{n≥0} regularizedHGFunCoeff(a,b,n) z^n` has sum `regularizedHGFun(a,b,z)`. The reciprocal
Gamma coefficients are totalized at poles, so no pole-exclusion hypothesis is required. -/
theorem hasSum_regularizedHGFun_of_card_le {a b : Multiset ℂ}
    (h : a.card ≤ b.card) (z : ℂ) :
    HasSum (fun n : ℕ => regularizedHGFunCoeff a b n * z ^ n)
      (regularizedHGFun a b z) := by
  have hr : (regularizedHGFunSeries a b).radius = ⊤ :=
    radius_regularizedHGFunSeries_eq_top h
  have hs := (regularizedHGFunSeries a b).hasSum (x := z) (by simp [hr])
  simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, regularizedHGFunSeries_coeff,
    smul_eq_mul, mul_comm, regularizedHGFun] using hs

/-- **Global sum of a regularized confluent hypergeometric series.** For all `a,b,z∈ℂ`, the
series `∑_{n≥0} regularizedHGFunCoeff({a},{b},n) z^n` has sum
`regularizedHGFun({a},{b},z)`. One numerator and one denominator parameter give infinite
convergence radius. The regularized coefficients retain the reciprocal-Gamma convention at
poles. -/
theorem hasSum_regularizedHGFun_singleton (a b z : ℂ) :
    HasSum (fun n : ℕ =>
      regularizedHGFunCoeff ({a} : Multiset ℂ) ({b} : Multiset ℂ) n * z ^ n)
      (regularizedHGFun ({a} : Multiset ℂ) ({b} : Multiset ℂ) z) :=
  hasSum_regularizedHGFun_of_card_le (by simp) z

end Complex
