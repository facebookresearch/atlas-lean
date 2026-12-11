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

/-- **Bernstein class condition.** Let `P` be a probability law on examples, let `H` index the
hypothesis class, let `loss h z` be the real loss of `h ∈ H` at the example `z`, let `hstar ∈ H`
be a reference hypothesis, and let `B` and `β` be real numbers.
`BernsteinClassCondition P loss hstar B β` holds when all of the following hold, and fails
otherwise:
* `B > 0` and `0 < β ≤ 1`;
* each loss `loss h` is measurable and integrable, so its risk `risk loss P h` is the real
  expectation `E[loss h]`;
* `hstar` minimizes the risk over `H`: `risk loss P hstar ≤ risk loss P h` for every `h`;
* each excess loss `g(z) = loss h z - loss hstar z` is square-integrable and satisfies
  `E[g²] ≤ B (E[g])^β`.

The left side is the second moment, not the variance. No uniform bound on the losses is assumed.

Source: P. L. Bartlett and S. Mendelson, *Empirical minimization*, Probability Theory and Related
Fields 135 (2006), 311–334, https://doi.org/10.1007/s00440-005-0462-3, Definition 2.6 of the
authors' copy (a `(β, B)`-Bernstein class), as presented in T. van Erven, P. Grünwald, N. Mehta,
M. Reid and R. Williamson, *Fast Rates in Statistical and Online Learning*, arXiv:1507.02592v2,
Definition 5.1 (the `(β, B)`-Bernstein condition). Both sources require `B ≥ 1`, and van Erven
et al. ask only for some reference in the class. The fixed risk-minimizing reference `hstar`, the
range `B > 0`, and the measurability, integrability and square-integrability conditions follow
the roadmap page for this condition. -/
def BernsteinClassCondition {H Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] (loss : H → Z → ℝ) (hstar : H) (B β : ℝ) : Prop :=
  0 < B ∧ β ∈ Set.Ioc 0 1 ∧
    (∀ h, Measurable (loss h) ∧ Integrable (loss h) P) ∧
    (∀ h, risk loss P hstar ≤ risk loss P h) ∧
    ∀ h, let g := fun z => loss h z - loss hstar z
      MemLp g 2 P ∧ (∫ z, (g z) ^ 2 ∂P) ≤ B * Real.rpow (∫ z, g z ∂P) β

end CSLibExt.MachineLearning.GeneralizationBounds
