/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Norm

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-order complementary filter responses

For a time constant $\tau>0$ and angular frequency $\omega$, the complex low-pass response is
$1/(1+i\omega\tau)$. Subtracting it from one gives the complementary high-pass response.
See Åström and Murray, *Feedback Systems*, 2nd ed., §9.6, Figure 9.14(a).
-/

@[expose] public section

namespace MathlibExt.ControlTheory

/-- The complex response of a first-order low-pass filter at dimensionless frequency
$x=\omega\tau$, the product of angular frequency and time constant. -/
noncomputable def firstOrderLowPass (x : ℝ) : ℂ :=
  1 / (1 + (x : ℂ) * Complex.I)

/-- The complementary high-pass response at dimensionless frequency $x=\omega\tau$. -/
noncomputable def firstOrderHighPass (x : ℝ) : ℂ := 1 - firstOrderLowPass x

private theorem firstOrderDenominator_ne_zero (x : ℝ) :
    (1 + (x : ℂ) * Complex.I : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp [Complex.mul_re] at hre

/-- At dimensionless frequency $x$, the complementary high-pass response is $ix/(1+ix)$. -/
theorem firstOrderHighPass_eq_div (x : ℝ) :
    firstOrderHighPass x = (x : ℂ) * Complex.I / (1 + (x : ℂ) * Complex.I) := by
  unfold firstOrderHighPass firstOrderLowPass
  field_simp [firstOrderDenominator_ne_zero x]
  ring

private theorem firstOrderDenominator_normSq (x : ℝ) :
    Complex.normSq (1 + (x : ℂ) * Complex.I) = 1 + x ^ 2 := by
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two]

/-- The squared magnitude of the first-order low-pass response at dimensionless frequency $x$
(the angular frequency times the time constant) is $1/(1+x^2)$. -/
theorem firstOrderLowPass_sq_norm (x : ℝ) :
    ‖firstOrderLowPass x‖ ^ 2 = 1 / (1 + x ^ 2) := by
  rw [Complex.sq_norm, firstOrderLowPass, Complex.normSq_div, Complex.normSq_one,
    firstOrderDenominator_normSq]

/-- The squared magnitude of the complementary first-order high-pass response at dimensionless
frequency $x$ (the angular frequency times the time constant) is $x^2/(1+x^2)$. -/
theorem firstOrderHighPass_sq_norm (x : ℝ) :
    ‖firstOrderHighPass x‖ ^ 2 = x ^ 2 / (1 + x ^ 2) := by
  rw [Complex.sq_norm, firstOrderHighPass_eq_div, Complex.normSq_div,
    firstOrderDenominator_normSq]
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two]

/-- First-order complementary filters at the same dimensionless frequency have squared gains
that sum to one. In particular each squared gain is in $[0,1]$. -/
theorem firstOrderFilters_sq_norm_sum (x : ℝ) :
    ‖firstOrderLowPass x‖ ^ 2 + ‖firstOrderHighPass x‖ ^ 2 = 1 := by
  rw [firstOrderLowPass_sq_norm, firstOrderHighPass_sq_norm, ← add_div]
  exact div_self (by positivity)

/-- At dimensionless frequency $x$, both squared gains of complementary first-order filters are
one half exactly when $|x|=1$, i.e. at either signed corner frequency. -/
theorem firstOrderFilters_half_power_iff (x : ℝ) :
    (‖firstOrderLowPass x‖ ^ 2 = 1 / 2 ∧ ‖firstOrderHighPass x‖ ^ 2 = 1 / 2) ↔ |x| = 1 := by
  have hden : (1 + x ^ 2 : ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    have hlow := h.1
    rw [firstOrderLowPass_sq_norm] at hlow
    field_simp [hden] at hlow
    have hs : |x| ^ 2 = 1 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg x, sq_nonneg (|x| - 1)]
  · intro h
    have hs : x ^ 2 = 1 := by rw [← sq_abs, h]; norm_num
    rw [firstOrderLowPass_sq_norm, firstOrderHighPass_sq_norm, hs]
    norm_num

end MathlibExt.ControlTheory
