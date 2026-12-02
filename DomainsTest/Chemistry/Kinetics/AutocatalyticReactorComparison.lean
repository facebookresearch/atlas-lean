/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Kinetics.AutocatalyticReactorComparison
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Numerical and boundary checks for autocatalytic reactor conversion

At rate and residence time one with feeds `(99/100, 1/100)`, compute the concentrations from
the profiles, check the steady-state residual, and compare conversions without invoking the
comparison theorem. Non-unit-total feeds separately test the initial condition and root selection.
-/

@[expose] public section

namespace Domains.Chemistry.Kinetics.AutocatalyticReactorComparison

-- Cross-multiplication tests the denominator in the logistic solution at the benchmark.
private theorem outlet_check : pfrOutletA 1 (99/100) (1/100) 1 = 99 / (99 + Real.exp 1) := by
  norm_num [pfrOutletA]
  field_simp

-- Start from the outlet rather than from the conversion bound.
private theorem conversion_lt_check : pfrConversion 1 (99/100) (1/100) 1 < 0.017 := by
  rw [pfrConversion, outlet_check]
  have he := Real.exp_one_lt_d9
  have hd : 0 < 99 + Real.exp 1 := by positivity
  field_simp [hd]
  linarith

-- Evaluate the radical itself, independently of the steady-state characterization.
private theorem tank_outlet_check : cstrOutletA 1 (99/100) (1/100) 1 = 9/10 := by
  norm_num [cstrOutletA, Real.sqrt_div]

example : let x := cstrOutletA 1 (99/100) (1/100) 1
    (99/100 - x) - 1 * 1 * x * (99/100 + 1/100 - x) = 0 ∧ x^2 - 2*x + 99/100 = 0 := by
  rw [tank_outlet_check]
  norm_num

private theorem tank_conversion_check : 0.09 < cstrConversion 1 (99/100) (1/100) 1 := by
  rw [cstrConversion, tank_outlet_check]
  norm_num

example : pfrConversion 1 (99/100) (1/100) 1 < cstrConversion 1 (99/100) (1/100) 1 :=
  conversion_lt_check.trans ((by norm_num : (0.017 : ℝ) < 0.09).trans tank_conversion_check)

-- A positive time with non-unit total and rate checks the exponent `k * (cAf + cBf) * τ`.
-- For these feeds, the tank at quarter time has roots 1 and 4; only 1 is admissible.
example : pfrOutletA 2 2 1 0 = 2 ∧ pfrOutletA 2 2 1 (1/2) = 6 / (2 + Real.exp 3) ∧
    cstrOutletA 2 2 1 (1/4) = 1 := by
  norm_num [pfrOutletA, cstrOutletA, Real.sqrt_div]

-- Check the volume balance when volume and flow are both two rather than one. The factor
-- `1/2` in the rate is required even though the residence time is one.
example {c : ℝ → ℝ} (h0 : c 0 = 99/100)
    (hc : ∀ v ∈ Set.Icc 0 2, HasDerivWithinAt c ((1/2) * (-c v * (1 - c v)))
      (Set.Icc 0 2) v) : 1 - c 2 / (99/100) < 1/11 := by
  rw [← benchmark_cstrConversion.1]
  apply stirredTank_outperforms_plugFlow (Q := 2) (by norm_num) (by norm_num) h0
  intro v hv
  simpa only [smul_eq_mul, one_div] using hc v hv

-- The formula bridge is algebraic, not a positivity theorem: at time zero with zero
-- total and nonzero initial parameter its two totalized expressions are still equal.
example : pfrOutletA 2 1 (-1) 0 = MathlibExt.Biology.Dynamics.Logistic.logistic 0 0 1 0 := by
  simpa only [add_neg_cancel, mul_zero, neg_zero] using pfrOutletA_eq_logistic 2 1 (-1) 0

end Domains.Chemistry.Kinetics.AutocatalyticReactorComparison
