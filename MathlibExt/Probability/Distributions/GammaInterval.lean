/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The gamma probability of an interval

For a shape `a > 0` and a rate `r > 0`, the gamma law gives a closed interval `[u, v]`, `u ≤ v`,
the interval integral of its density from `u` to `v`.

## Main results

* `ProbabilityTheory.gammaMeasure_real_Icc`: `(gammaMeasure a r).real (Icc u v)` is
  `∫ x in u..v, gammaPDFReal a r x`.
-/

open MeasureTheory Set

namespace ProbabilityTheory

@[expose] public section

/-- **Gamma probability of an interval.** For a shape `a > 0`, a rate `r > 0` and real numbers
`u ≤ v`, the gamma law of shape `a` and rate `r` gives the interval `[u, v]` the probability

  `∫ x in u..v, gammaPDFReal a r x`,

the integral of its density from `u` to `v`.

Source: derived here from the definition of `gammaMeasure` as the measure with density `gammaPDF`
with respect to Lebesgue measure. -/
theorem gammaMeasure_real_Icc {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {u v : ℝ} (huv : u ≤ v) :
    (gammaMeasure a r).real (Icc u v) = ∫ x in u..v, gammaPDFReal a r x := by
  rw [measureReal_def, gammaMeasure, withDensity_apply _ measurableSet_Icc,
    intervalIntegral.integral_of_le huv, ← integral_Icc_eq_integral_Ioc]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (gammaPDFReal_nonneg ha hr))
    (measurable_gammaPDFReal a r).aestronglyMeasurable).symm

end

end ProbabilityTheory
