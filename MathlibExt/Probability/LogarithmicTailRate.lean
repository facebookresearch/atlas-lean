/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Data.EReal.Inv
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Logarithmic tail rates on an interval

A large deviation property at a speed `βₙ → ∞` for real random variables `Xₙ` with
`E[Xₙ] / βₙ → ξ`: a function `W`, positive away from `ξ`, such that
`βₙ⁻¹ log P(Xₙ ≤ βₙ x) → -W(x)` on the left of `ξ` and `βₙ⁻¹ log P(Xₙ ≥ βₙ x) → -W(x)` on its
right.

## References

[P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§IX.10, Definition IX.5 and Eq. (84),
pp. 699–700)][flajolet2009analytic]
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MathlibExt.Probability.LogarithmicTailRate

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Logarithmic tail rate on an interval.** Let `μ` be a probability measure on `Ω`, let
`X n : Ω → ℝ` be integrable random variables, let `β n` be positive reals with `β n → ∞`, and let
`ξ ≠ 0` and `x₀ ≤ ξ ≤ x₁` with `E[X n] / β n → ξ`. A function `W : ℝ → ℝ`, of which only the
values on `[x₀, x₁]` matter, is a logarithmic tail rate of `X` at speed `β` on `[x₀, x₁]` if
`W x > 0` for every `x ∈ [x₀, x₁]` with `x ≠ ξ`, and, as `n → ∞`,
`(β n)⁻¹ log P(X n ≤ β n x) → -W x` for every `x` with `x₀ ≤ x ≤ ξ` and
`(β n)⁻¹ log P(X n ≥ β n x) → -W x` for every `x` with `ξ ≤ x ≤ x₁`.
The logarithm is `ENNReal.log`, with `log 0 = -∞`, and the products and limits are taken in the
extended reals; a limit equal to the real number `-W x` forces the probability to be positive for
all large `n`. The predicate includes the assumptions on `μ`, `X`, `β`, `ξ`, `x₀` and `x₁`, and is
false when one of them fails.

Here every `β n` is positive, and the mean condition is `E[X n] / β n → ξ`; the source asks for
`β n → ∞` and `E[X n] ∼ ξ β n`, which is the same mean condition since `ξ ≠ 0`.

Source: [P. Flajolet and R. Sedgewick, *Analytic Combinatorics* (§IX.10, Definition IX.5 and
Eq. (84), pp. 699–700)][flajolet2009analytic]. -/
def IsLogarithmicTailRate (μ : ProbabilityMeasure Ω) (X : ℕ → Ω → ℝ) (β : ℕ → ℝ)
    (ξ x₀ x₁ : ℝ) (W : ℝ → ℝ) : Prop :=
  (∀ n, Integrable (X n) (μ : Measure Ω)) ∧ (∀ n, 0 < β n) ∧ Tendsto β atTop atTop ∧
    Tendsto (fun n => (∫ ω, X n ω ∂(μ : Measure Ω)) / β n) atTop (𝓝 ξ) ∧ ξ ≠ 0 ∧
    x₀ ≤ ξ ∧ ξ ≤ x₁ ∧
    (∀ x ∈ Set.Icc x₀ x₁, x ≠ ξ → 0 < W x) ∧
    (∀ x ∈ Set.Icc x₀ ξ, Tendsto (fun n => ((β n : EReal))⁻¹ *
        ENNReal.log ((μ : Measure Ω) {ω | X n ω ≤ β n * x})) atTop (𝓝 ((-W x : ℝ) : EReal))) ∧
    (∀ x ∈ Set.Icc ξ x₁, Tendsto (fun n => ((β n : EReal))⁻¹ *
        ENNReal.log ((μ : Measure Ω) {ω | β n * x ≤ X n ω})) atTop (𝓝 ((-W x : ℝ) : EReal)))

end MathlibExt.Probability.LogarithmicTailRate
