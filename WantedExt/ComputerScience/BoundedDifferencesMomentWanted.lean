/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Concentration.McDiarmidPi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

/-!
# Moment form of the bounded differences inequality
-/

open MeasureTheory

namespace ProbabilityTheory

/-- **Moment form of the bounded differences inequality.** Let `μ i` be the laws of
independent random variables in a common measurable space, and let `f` be measurable.
If changing one coordinate changes `f` by at most `β ≥ 0`, then for every real `p ≥ 2`,
the centered Lᵖ norm is at most `2 * Real.sqrt (n * p) * β`.

Independence is represented by the product law `Measure.pi μ`; the marginals may differ.
The extended-valued norm bound also asserts finiteness.

Source: O. Bousquet, Y. Klochkov and N. Zhivotovskiy, *Sharper Bounds for Uniformly Stable
Algorithms*, COLT 2020, arXiv:1910.07833, Lemma 2. -/
public theorem_wanted eLpNorm_sub_integral_le_of_bounded_differences
    {n : ℕ} {𝓧 : Type*} [MeasurableSpace 𝓧] (μ : Fin n → Measure 𝓧)
    [∀ i, IsProbabilityMeasure (μ i)] (f : (Fin n → 𝓧) → ℝ) (hf : Measurable f)
    (β : ℝ) (hβ : 0 ≤ β)
    (hfc : ∀ x i y, |f (Function.update x i y) - f x| ≤ β) (p : ℝ) (hp : 2 ≤ p) :
    eLpNorm (fun x => f x - ∫ y, f y ∂Measure.pi μ) (ENNReal.ofReal p) (Measure.pi μ) ≤
      ENNReal.ofReal (2 * Real.sqrt ((n : ℝ) * p) * β)

end ProbabilityTheory
