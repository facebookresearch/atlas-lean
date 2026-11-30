/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import MathlibExt.Probability.ProductEstimator

/-!
# Concentration of a product of Bernoulli sample means

The probability space carries one jointly independent family indexed by both
stage and trial. Success probabilities can depend on the stage, but not on the
trial within a stage. The interval is relative to the product of the reference
probabilities, not to the mean of the estimator.

## References

- David A. Levin and Yuval Peres, *Markov Chains and Mixing Times*, second
  edition, AMS, 2017, proof of Theorem 14.14, pp. 211–212, (14.24)–(14.27)
  and the subsequent Chebyshev bound.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace MathlibExt.Probability.ProductEstimator

/-- Product-estimator concentration with the sample size of Levin and Peres.
The real sample-size lower bound is equivalent to the corresponding ceiling
bound for the natural number `a`. The lower probability bound is interpreted
in `ℝ≥0∞`, so it is zero when `η ≥ 1`. -/
theorem_wanted concentration_of_independent_bernoulli_trials
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n q a : ℕ} (hn : 0 < n) (hq : 0 < q) {ε η : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (hη : 0 < η)
    (hsize : 27 * (q : ℝ) * (n : ℝ) / (η * ε ^ 2) ≤ (a : ℝ))
    (trial : Fin n × Fin a → Ω → Bool)
    (hmeas : ∀ t, Measurable (trial t)) (hindep : iIndepFun trial μ)
    (p r : Fin n → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (htrial : ∀ i j, μ {ω | trial (i, j) ω = true} = ENNReal.ofReal (p i))
    (hr : ∀ i, 1 / (Real.exp 1 * (q : ℝ)) ≤ r i)
    (hbias : ∀ i, |p i - r i| ≤ ε / (6 * Real.exp 1 * (q : ℝ) * (n : ℝ))) :
    ENNReal.ofReal (1 - η) ≤
      μ {ω | estimate (fun i j => trial (i, j) ω) ∈
        Set.Icc ((1 - ε) * ∏ i, r i) ((1 + ε) * ∏ i, r i)}

/-- Product-estimator concentration for finite-set sampling with stage-dependent
success events. The conclusion includes the product mean and the individual
second moments. The relative-bias and sample-size conditions are the general
form obtained by applying the same variance argument with lower bound `b`. -/
theorem_wanted concentration_of_independent_finite_event_samples
    {Ω S : Type*} [MeasurableSpace Ω] [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n a : ℕ} (hn : 0 < n) {ε η b : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (hη : 0 < η) (hb : 0 < b)
    (hsize : 48 * (n : ℝ) ≤ 5 * η * ε ^ 2 * (a : ℝ) * b)
    (sample : Fin n × Fin a → Ω → S)
    (hmeas : ∀ t, Measurable (sample t)) (hindep : iIndepFun sample μ)
    (law : Fin n → Measure S) (hlaw : ∀ i, IsProbabilityMeasure (law i))
    (hsample : ∀ i j, μ.map (sample (i, j)) = law i)
    (event : Fin n → Set S) (r : Fin n → ℝ)
    (hr : ∀ i, b ≤ r i)
    (hbias : ∀ i, |(law i (event i)).toReal - r i| ≤ ε / (6 * (n : ℝ)) * r i) :
    let p := fun i => (law i (event i)).toReal
    let hit := fun (i : Fin n) (j : Fin a) (ω : Ω) =>
      @decide (sample (i, j) ω ∈ event i) (Classical.propDecidable _)
    let fraction := fun (i : Fin n) (ω : Ω) => successFraction (fun j => hit i j ω)
    let product := fun ω => estimate (fun i j => hit i j ω)
    (∫ ω, product ω ∂μ) = ∏ i, p i ∧
      (∀ i, (∫ ω, (fraction i ω) ^ 2 ∂μ) = (p i) ^ 2 + p i * (1 - p i) / (a : ℝ)) ∧
      ENNReal.ofReal (1 - η) ≤ μ {ω | product ω ∈
        Set.Icc ((1 - ε) * ∏ i, r i) ((1 + ε) * ∏ i, r i)}

end MathlibExt.Probability.ProductEstimator
