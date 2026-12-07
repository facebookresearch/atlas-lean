/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The logarithm of a local Rankin factor

* `MetaMathlibExt.RankinLocal.exists_inv_four_factors_eq_exp`: for `x ≥ 0` with `|λ|² x < 1` and
  `|μ|² x < 1`, `((1 - λλ̄x)(1 - λμ̄x)(1 - μλ̄x)(1 - μμ̄x))⁻¹ = exp T` for some real `T` with
  `T ≥ |λ + μ|² x`.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530, Démonstration 5.2.
-/

@[expose] public section

set_option autoImplicit false

open Complex

namespace MetaMathlibExt.RankinLocal

-- `(λλ̄)^n + (λμ̄)^n + (μλ̄)^n + (μμ̄)^n = ‖λ^n + μ^n‖²`.
theorem four_pow_sum_eq (lam mu : ℂ) (n : ℕ) :
    (lam * (starRingEnd ℂ) lam) ^ n + (lam * (starRingEnd ℂ) mu) ^ n +
        (mu * (starRingEnd ℂ) lam) ^ n + (mu * (starRingEnd ℂ) mu) ^ n =
      ((‖lam ^ n + mu ^ n‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_add, map_pow, map_pow]
  ring

/-- **The logarithm of a local Rankin factor.** Let `λ, μ ∈ ℂ` and `x ≥ 0` with `|λ|² x < 1` and
`|μ|² x < 1`, and let
`P = (1 - λλ̄x)(1 - λμ̄x)(1 - μλ̄x)(1 - μμ̄x)`. Then `P⁻¹ = exp T` for some real number `T` with
`T ≥ |λ + μ|² x`.

The statement records only this lower bound. In the proof, `T = ∑_{n ≥ 1} (x^n / n) |λ^n + μ^n|²`,
the sum of the four series `-log(1 - e x) = ∑_n (e x)^n / n`, since `∑_e e^n = |λ^n + μ^n|²` over
the four products `e`; its terms are non-negative, and its first term is `|λ + μ|² x`.

The four products `λλ̄, λμ̄, μλ̄, μμ̄` are the eigenvalues of `φ_p ⊗ φ̄_p` for a matrix `φ_p` with
eigenvalues `λ, μ`, so `P⁻¹` is the local factor of Rankin's `L(s)` at `x = p^(-s)`, and
`log P⁻¹ ≥ |Tr φ_p|² p^(-s)` is the inequality behind Rankin's bound.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
(1974), 507–530, Démonstration 5.2 (the series `∑_m ∑_p |Tr(φ_p^m)|² p^(-ms) / m`, which has
non-negative coefficients and equals `log L(s)`). -/
theorem exists_inv_four_factors_eq_exp {lam mu : ℂ} {x : ℝ} (hx : 0 ≤ x)
    (hl : ‖lam‖ ^ 2 * x < 1) (hm : ‖mu‖ ^ 2 * x < 1) :
    ∃ T : ℝ, ‖lam + mu‖ ^ 2 * x ≤ T ∧
      ((1 - lam * (starRingEnd ℂ) lam * x) * (1 - lam * (starRingEnd ℂ) mu * x) *
          (1 - mu * (starRingEnd ℂ) lam * x) * (1 - mu * (starRingEnd ℂ) mu * x))⁻¹ =
        (Real.exp T : ℂ) := by
  have hlm : ‖lam‖ * ‖mu‖ * x < 1 := by
    have h1 : (‖lam‖ * ‖mu‖ * x) ^ 2 < 1 := by
      calc (‖lam‖ * ‖mu‖ * x) ^ 2 = (‖lam‖ ^ 2 * x) * (‖mu‖ ^ 2 * x) := by ring
        _ < 1 := by
          have h0 : 0 ≤ ‖mu‖ ^ 2 * x := by positivity
          nlinarith
    nlinarith [sq_nonneg (‖lam‖ * ‖mu‖ * x - 1), show 0 ≤ ‖lam‖ * ‖mu‖ * x by positivity]
  have hn : ∀ a b : ℂ, ‖a‖ * ‖b‖ * x < 1 → ‖a * (starRingEnd ℂ) b * x‖ < 1 := by
    intro a b h
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hx]
    exact h
  have h1 := Complex.hasSum_taylorSeries_neg_log (hn lam lam (by nlinarith [hl]))
  have h2 := Complex.hasSum_taylorSeries_neg_log (hn lam mu hlm)
  have h3 := Complex.hasSum_taylorSeries_neg_log (hn mu lam (by linarith [hlm]))
  have h4 := Complex.hasSum_taylorSeries_neg_log (hn mu mu (by nlinarith [hm]))
  have hS := ((h1.add h2).add h3).add h4
  set t : ℕ → ℝ := fun n => x ^ n / n * ‖lam ^ n + mu ^ n‖ ^ 2 with ht
  have hterm : ∀ n : ℕ, (lam * (starRingEnd ℂ) lam * x) ^ n / n +
      (lam * (starRingEnd ℂ) mu * x) ^ n / n + (mu * (starRingEnd ℂ) lam * x) ^ n / n +
      (mu * (starRingEnd ℂ) mu * x) ^ n / n = ((t n : ℝ) : ℂ) := by
    intro n
    have := four_pow_sum_eq lam mu n
    simp only [ht, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_natCast]
    rw [mul_pow, mul_pow, mul_pow, mul_pow]
    rw [Complex.ofReal_pow] at this
    linear_combination ((x : ℂ) ^ n / n) * this
  simp_rw [hterm] at hS
  set S := -Complex.log (1 - lam * (starRingEnd ℂ) lam * x) +
    -Complex.log (1 - lam * (starRingEnd ℂ) mu * x) +
    -Complex.log (1 - mu * (starRingEnd ℂ) lam * x) +
    -Complex.log (1 - mu * (starRingEnd ℂ) mu * x) with hSdef
  have htR : HasSum t (S.re) := by
    have := Complex.hasSum_re hS
    simpa only [Complex.ofReal_re] using this
  have hSreal : S = (S.re : ℂ) := by
    have h := Complex.hasSum_ofReal.2 htR
    exact h.unique hS |>.symm
  refine ⟨S.re, ?_, ?_⟩
  · have ht0 : ∀ n, 0 ≤ t n := fun n => by simp only [ht]; positivity
    have := le_hasSum htR 1 (fun n _ => ht0 n)
    simp only [ht, pow_one, Nat.cast_one, div_one] at this
    linarith
  · have hne : ∀ a b : ℂ, ‖a‖ * ‖b‖ * x < 1 → 1 - a * (starRingEnd ℂ) b * x ≠ 0 := by
      intro a b h e
      have := hn a b h
      rw [show a * (starRingEnd ℂ) b * x = 1 from (sub_eq_zero.1 e).symm, norm_one] at this
      exact lt_irrefl _ this
    rw [Complex.ofReal_exp, ← hSreal, hSdef]
    simp only [Complex.exp_add, Complex.exp_neg]
    rw [Complex.exp_log (hne _ _ (by nlinarith [hl])), Complex.exp_log (hne _ _ hlm),
      Complex.exp_log (hne _ _ (by linarith [hlm])), Complex.exp_log (hne _ _ (by nlinarith [hm]))]
    simp only [mul_inv]

end MetaMathlibExt.RankinLocal
