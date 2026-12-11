/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GeneralizationBounds.FiniteClass
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # Bernstein class condition for fast excess-risk rates -/

@[expose] public section

open MeasureTheory

namespace CSLibExt.MachineLearning.GeneralizationBounds

/-- **Bernstein class condition.** For a probability law `P` on examples, let `H` index the
hypothesis class. The reference `hstar : H` minimizes expected risk over `H`. Losses are
measurable and have finite real expectations; there is no uniform bound on their range.
For `B > 0` and `0 < β ≤ 1`, every excess loss `g(z) = loss h z - loss hstar z` must be
square-integrable and satisfy `E[g²] ≤ B (E[g])^β`. The left side is the second moment, not the
variance.

Source: the second-moment inequality of Bartlett and Mendelson, as presented in T. van Erven,
P. Grünwald, N. Mehta, M. Reid and R. Williamson, *Fast Rates in Statistical and Online Learning*,
arXiv:1507.02592v2, Definition 5.1. The fixed reference, finite expectations without a uniform
loss bound, and allowance of all `B > 0` are the conventions of this formulation. -/
def BernsteinClassCondition {H Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] (loss : H → Z → ℝ) (hstar : H) (B β : ℝ) : Prop :=
  0 < B ∧ β ∈ Set.Ioc 0 1 ∧
    (∀ h, Measurable (loss h) ∧ Integrable (loss h) P) ∧
    (∀ h, risk loss P hstar ≤ risk loss P h) ∧
    ∀ h, let g := fun z => loss h z - loss hstar z
      MemLp g 2 P ∧ (∫ z, (g z) ^ 2 ∂P) ≤ B * Real.rpow (∫ z, g z ∂P) β

end CSLibExt.MachineLearning.GeneralizationBounds
