/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.PowerSeries.ExponentialDifferentialEquation

/-! # Tests for linear differential equations of formal power series -/

namespace MathlibExtTest.RingTheory.PowerSeries.ExponentialDifferentialEquation

-- Uniqueness needs only unique division by positive natural numbers, not a rational algebra.
example {a f g : PowerSeries ℤ} (hf : PowerSeries.derivative f = a * f)
    (hg : PowerSeries.derivative g = a * g)
    (h0 : PowerSeries.constantCoeff f = PowerSeries.constantCoeff g) : f = g :=
  PowerSeries.eq_of_derivative_eq_mul_self hf hg h0

-- The exponential-substitution corollary packages the rational-algebra instance.
example {F A : PowerSeries ℚ} (hF : PowerSeries.constantCoeff F = 0)
    (hA : PowerSeries.constantCoeff A = 1)
    (hd : PowerSeries.derivative A = PowerSeries.derivative F * A) :
    A = PowerSeries.subst F (PowerSeries.exp ℚ) :=
  PowerSeries.eq_subst_exp_of_derivative hF hA hd

end MathlibExtTest.RingTheory.PowerSeries.ExponentialDifferentialEquation
