/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Mixed moment growth implies mixed sub-exponential tails

A tail bound from mixed linear and square-root growth of real moments.
-/

open MeasureTheory

namespace ProbabilityTheory

/-- **Mixed moment growth implies mixed sub-exponential tails.** If the `Lᵖ` norm of a real
random variable is at most `a * p + b * Real.sqrt p` for every real `p ≥ p₀`, where
`a, b ≥ 0` and `p₀ ≥ 1`, then its strict upper tail at
`exp(1) * (a * pδ + b * sqrt(pδ))`, with `pδ = max p₀ (log(exp(1) / δ))`, has probability
at most `δ`; the complementary event has probability at least `1 - δ`.

Taking `p₀ = 2` gives the mixed moment bound starting at exponent two. Taking `p₀ = 1`
gives the refinement with `pδ = log(exp(1) / δ)`, since this logarithm is at least one
for `0 < δ < 1`. We explicitly assume that the random variable is almost everywhere
strongly measurable.

Source: O. Bousquet, Y. Klochkov and N. Zhivotovskiy, *Sharper Bounds for Uniformly Stable
Algorithms*, COLT (2020), Lemma 1, https://arxiv.org/abs/1910.07833. -/
public theorem_wanted mixedMomentGrowth_tail_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ)
    (hY : AEStronglyMeasurable Y μ) (a b p₀ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp₀ : 1 ≤ p₀)
    (hmoment : ∀ p : ℝ, p₀ ≤ p →
      eLpNorm Y (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (a * p + b * Real.sqrt p))
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ_lt_one : δ < 1) :
    let pδ := max p₀ (Real.log (Real.exp 1 / δ))
    let t := Real.exp 1 * (a * pδ + b * Real.sqrt pδ)
    μ.real {ω | t < |Y ω|} ≤ δ ∧ 1 - δ ≤ μ.real {ω | |Y ω| ≤ t}

end ProbabilityTheory
