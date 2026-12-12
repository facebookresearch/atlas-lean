/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Ring

/-!
# Variance of a residual with two predictors

The two outcome–predictor covariances need not vanish. In particular, the formula
also applies when the outcome and the predictors are measured in the same sample.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- For three square-integrable real functions `Y, X, Z` under a finite measure `μ` and
fixed real slopes `a, b`, the variance of `Y − (aX + bZ)` is the sum of the three diagonal
variance terms and the three cross terms. No independence is assumed.

Sources: derived here by covariance bilinearity and `Var(X) = Cov(X, X)`; the two-sample
specialization is the denominator of Sanderson, Davey Smith, Windmeijer and Bowden (2019), Eq. (13),
https://doi.org/10.1093/ije/dyy262. -/
theorem variance_two_predictor_residual {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {Y X Z : Ω → ℝ}
    (hY : MemLp Y 2 μ) (hX : MemLp X 2 μ) (hZ : MemLp Z 2 μ) (a b : ℝ) :
    Var[fun ω ↦ Y ω - (a * X ω + b * Z ω); μ] =
      Var[Y; μ] + a ^ 2 * Var[X; μ] + b ^ 2 * Var[Z; μ] + 2 * a * b * cov[X, Z; μ] -
        2 * a * cov[Y, X; μ] - 2 * b * cov[Y, Z; μ] := by
  have ha : MemLp (fun ω ↦ a * X ω) 2 μ := hX.const_mul a
  have hb : MemLp (fun ω ↦ b * Z ω) 2 μ := hZ.const_mul b
  change Var[Y - ((fun ω ↦ a * X ω) + fun ω ↦ b * Z ω); μ] = _
  rw [variance_sub hY (ha.add hb), variance_add ha hb, covariance_add_right hY ha hb]
  simp only [variance_const_mul, covariance_const_mul_left, covariance_const_mul_right]
  ring

end ProbabilityTheory
