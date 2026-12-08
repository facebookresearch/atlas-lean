/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Finite first moments and the extended-real integral on the line

Borel probability measures on `ℝ` with finite first moment, and the $(-\infty, \infty]$-valued
integral of a real function as the difference of the lower Lebesgue integrals of its positive and
negative parts.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MathlibExt.Probability.ConvexOrder

/-- **Finite first moment of a probability measure on the line.** A Borel probability measure on `ℝ`
has finite first moment when the identity is integrable. Since `ℝ` carries its Borel
measurable-space structure, every $\mathrm{ProbabilityMeasure}\ \mathbb{R}$ is a Borel probability
measure. -/
def HasFiniteFirstMoment (μ : ProbabilityMeasure ℝ) : Prop :=
  Integrable (fun x : ℝ => x) (μ : Measure ℝ)

/-- **Probability measures on the line with finite first moment.** $\mathcal{P}_1(\mathbb{R})$:
Borel probability measures on `ℝ` with finite first moment. -/
def P1 : Type :=
  { μ : ProbabilityMeasure ℝ // HasFiniteFirstMoment μ }

/-- **Extended-real integral of a real function.** The extended-real integral of a real function `φ`
against a measure `μ`, valued in $(-\infty, \infty]$: the difference of the lower Lebesgue integrals
of the positive and negative parts,
$\int^{-} \max(\varphi(x), 0)\,d\mu(x) - \int^{-} \max(-\varphi(x), 0)\,d\mu(x)$. When the
negative-part integral is finite this is never $-\infty$; it is $+\infty$ exactly when the
positive-part integral is infinite. -/
noncomputable def erealIntegral (μ : Measure ℝ) (φ : ℝ → ℝ) : EReal :=
  ENNReal.toEReal (∫⁻ x, ENNReal.ofReal (φ x) ∂μ) -
    ENNReal.toEReal (∫⁻ x, ENNReal.ofReal (-φ x) ∂μ)

end MathlibExt.Probability.ConvexOrder
