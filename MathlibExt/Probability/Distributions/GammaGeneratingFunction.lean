/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gamma
import MathlibExt.Probability.Distributions.Gamma

/-!
# The generating function of the gamma law

For a random variable `X` with the gamma law of shape `a > 0` and rate `r > 0`
(`ProbabilityTheory.gammaMeasure a r`) and a real `q > 0` with `log q < r`, the generating
function is `E[q ^ X] = (r / (r - log q)) ^ a`: it is the moment generating function
`E[exp (t X)] = (r / (r - t)) ^ a` (`ProbabilityTheory.mgf_gammaMeasure_of_lt`) at `t = log q`.
For `0 < q ≤ 1` the condition `log q < r` always holds.

## Main results

* `gammaPDFReal_natCast`: for a natural shape `k ≥ 1` the gamma density is the Erlang density
  `r (r x) ^ (k - 1) e^(-r x) / (k - 1)!` on `x ≥ 0`; the existing
  `gammaPDF_natCast_add_one_of_nonneg` gives the same form of the `ℝ≥0∞`-valued density `gammaPDF`
  at shape `n + 1`.
* `integral_gammaMeasure_eq_setIntegral_Ioi`: an integral against the gamma law is the integral
  of the density times the integrand over `(0, ∞)`.
* `integral_const_rpow_gammaMeasure`: `E[q ^ X] = (r / (r - log q)) ^ a`.
-/

@[expose] public section

open MeasureTheory Set

namespace ProbabilityTheory

/-- **Erlang form of the gamma density.** For a natural shape `k ≥ 1`, a real rate `r` and a real
`x ≥ 0`, the gamma density of shape `k` and rate `r` at `x` is
`r (r x) ^ (k - 1) e^(-r x) / (k - 1)!`. -/
theorem gammaPDFReal_natCast {k : ℕ} (hk : 1 ≤ k) (r : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    gammaPDFReal k r x =
      r * (r * x) ^ (k - 1) * Real.exp (-(r * x)) / ((k - 1).factorial : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [gammaPDFReal, ite_eq_left hx, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    Real.Gamma_nat_eq_factorial, add_sub_cancel_right, ← Nat.cast_add_one, Real.rpow_natCast,
    Real.rpow_natCast, mul_pow, pow_succ]
  ring

/-- **Integrals against the gamma law as integrals of the density.** For shape `a > 0`, rate
`r > 0` and every real function `f`, `∫ f dGamma(a, r) = ∫_{(0, ∞)} p(x) f(x) dx`, where `p` is
the gamma density of shape `a` and rate `r`. Both sides are `0` when `f` is not integrable
against the gamma law. -/
theorem integral_gammaMeasure_eq_setIntegral_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (f : ℝ → ℝ) :
    ∫ x, f x ∂gammaMeasure a r = ∫ x in Ioi 0, gammaPDFReal a r x * f x := by
  rw [integral_gammaMeasure_eq_integral_smul]
  simp_rw [toReal_gammaPDF ha hr, smul_eq_mul]
  refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
  filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with x hx hxI
  have hx0 : x < 0 := lt_of_le_of_ne (not_lt.mp hxI) hx
  simp [gammaPDFReal, not_le.mpr hx0]

/-- **Integrability for the generating function of the gamma law.** For shape `a > 0`, rate
`r > 0` and a real `q > 0` with `log q < r`, the function `x ↦ q ^ x` is integrable against the
gamma law of shape `a` and rate `r`. -/
theorem integrable_const_rpow_gammaMeasure {a r q : ℝ} (ha : 0 < a) (hr : 0 < r) (hq : 0 < q)
    (hqr : Real.log q < r) : Integrable (fun x ↦ q ^ x) (gammaMeasure a r) := by
  simpa only [Real.rpow_def_of_pos hq] using integrable_exp_mul_gammaMeasure ha hr hqr

/-- **Generating function of the gamma law.** For shape `a > 0`, rate `r > 0` and a real `q > 0`
with `log q < r` (for instance `0 < q ≤ 1`), a random variable `X` with the gamma law of shape
`a` and rate `r` satisfies `E[q ^ X] = (r / (r - log q)) ^ a`. -/
theorem integral_const_rpow_gammaMeasure {a r q : ℝ} (ha : 0 < a) (hr : 0 < r) (hq : 0 < q)
    (hqr : Real.log q < r) :
    ∫ x, q ^ x ∂gammaMeasure a r = (r / (r - Real.log q)) ^ a := by
  have h := mgf_gammaMeasure_of_lt ha hr hqr
  simpa only [mgf, id, Real.rpow_def_of_pos hq] using h

end ProbabilityTheory
