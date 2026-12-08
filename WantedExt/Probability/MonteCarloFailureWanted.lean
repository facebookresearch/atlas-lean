/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.IdentDistrib
public import MathlibExt.Probability.HoeffdingBernoulliSumAbsTail

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace WantedExt.Probability.MonteCarloFailure

/-- **Monte Carlo estimate of a failure probability.** For `n > 0` independent, identically
distributed samples and a measurable real limit-state function `g`, failure means `g ≤ 0`,
including equality. The sample mean of the failure indicators estimates the failure probability
with absolute error greater than `ε > 0` with probability at most `2 * exp (-2 * ε^2 * n)`.
For `0 < δ < 1`, at least `log (2 / δ) / (2 * ε^2)` samples ensure error probability at most `δ`.
The measurable sample-value type `S` includes random vectors; `IdentDistrib` supplies almost
everywhere measurability of the samples. This is absolute-error control; relative-error
guarantees, importance sampling, and variance reduction are outside this statement.

This is the sample-mean specialization of
`ProbabilityTheory.hoeffding_bernoulli_sum_abs_tail`.
Source: W. Hoeffding, *Probability inequalities for sums of bounded random variables*,
Journal of the American Statistical Association 58 (1963), 13–30, Theorem 2. -/
public theorem_wanted monteCarloFailureProbability {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → S)
    (hind : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X ⟨0, hn⟩) P P)
    (g : S → ℝ) (hg : Measurable g) {ε : ℝ} (hε : 0 < ε) :
    let s := {z | g z ≤ 0}
    let p := P.real (X ⟨0, hn⟩ ⁻¹' s)
    let estimate := fun ω => (∑ i, s.indicator (fun _ => (1 : ℝ)) (X i ω)) / (n : ℝ)
    let bad := {ω | ε < |estimate ω - p|}
    P.real bad ≤ 2 * Real.exp (-2 * ε ^ 2 * (n : ℝ)) ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 →
        Real.log (2 / δ) / (2 * ε ^ 2) ≤ (n : ℝ) → P.real bad ≤ δ

end WantedExt.Probability.MonteCarloFailure
