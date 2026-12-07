/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Beta

/-!
# A Beta density with one-sided endpoint values

`closedBetaPDF a b` agrees with Mathlib's `betaPDF a b` away from zero and one; at zero and
one it takes the one-sided values that its docstring describes.

## Main definitions

* `ProbabilityTheory.closedBetaPDF`: the Beta density with one-sided values at zero and one.

## Main results

* `ProbabilityTheory.closedBetaPDF_ae`: `closedBetaPDF a b` equals `betaPDF a b` almost
  everywhere for Lebesgue measure.
* `ProbabilityTheory.measurable_closedBetaPDF`: `closedBetaPDF a b` is measurable.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-- For positive shapes $a,b$, the Beta density on $(0,1)$ is
$x^{a-1}(1-x)^{b-1}/B(a,b)$ and is zero outside $[0,1]$. At zero its one-sided value is
$+\infty$, $1/B(a,b)$ or zero according as $a<1$, $a=1$ or $a>1$; at one the same rule
uses $b$. Values lie in the extended nonnegative reals. -/
def closedBetaPDF (a b x : ℝ) : ℝ≥0∞ :=
  if x = 0 then ENNReal.ofReal (1 / beta a b) * (0 : ℝ≥0∞) ^ (a - 1)
  else if x = 1 then ENNReal.ofReal (1 / beta a b) * (0 : ℝ≥0∞) ^ (b - 1)
  else betaPDF a b x

/-- The Beta density with one-sided endpoint values, `closedBetaPDF a b`, equals `betaPDF a b`
almost everywhere for Lebesgue measure on the real line. -/
theorem closedBetaPDF_ae (a b : ℝ) : closedBetaPDF a b =ᵐ[volume] betaPDF a b := by
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0, Measure.ae_ne (volume : Measure ℝ) 1]
    with x h0 h1
  simp [closedBetaPDF, h0, h1]

/-- The Beta density with the two one-sided endpoint values is measurable on the real line. -/
@[fun_prop] theorem measurable_closedBetaPDF (a b : ℝ) : Measurable (closedBetaPDF a b) := by
  unfold closedBetaPDF
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (Measurable.ite (measurableSet_singleton 1) measurable_const
      (measurable_betaPDFReal a b).ennreal_ofReal)

end ProbabilityTheory
