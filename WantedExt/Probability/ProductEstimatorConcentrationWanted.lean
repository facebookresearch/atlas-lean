/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import MathlibExt.Probability.ProductEstimator

/-!
# Concentration of a product of Bernoulli sample means

The probability space carries one jointly independent family indexed by both stage and trial.
Success probabilities can depend on the stage, but not on the trial within a stage. The
interval is relative to the product of the reference probabilities, not the estimator mean.

The use of the Dyer–Frieze bound here is a specialization, not a verbatim statement from
Levin and Peres. For `η < 1`, apply it to Bernoulli indicators with relative accuracy `ε/2`.
The assumptions imply `p_i ≥ 5/(6 e q)`, so `E[X_i²] / E[X_i]² = 1/p_i ≤ 6 e q / 5`.
The parameter `B = a η ε²/(8 n)` is large enough since `B ≥ 27q/8 ≥ 6 e q/5`; the sample
size `2 B n/(η (ε/2)²)` in that bound is then exactly `a`. Thus the product of the sample
means is within relative error `ε/2` of `∏ i, p_i` with probability at least `1 - η`.

For the change of center, write `d = ε/(6 n)` and `R = ∏ i, r_i`. Each ratio `p_i/r_i` is
between `1 - d` and `1 + d`. Bernoulli's inequality gives `(1 - d)^n ≥ 1 - ε/6`; since
`(1 + d)(1 - d) ≤ 1`, it also gives `(1 + d)^n ≤ 1/(1 - ε/6)`. Multiplying these product
bounds by `1 - ε/2` and `1 + ε/2`, respectively, places the interval for the estimator
inside `[(1 - ε)R, (1 + ε)R]`. For `η ≥ 1` the lower probability bound is zero.

## References

- David A. Levin and Yuval Peres, *Markov Chains and Mixing Times*, second edition,
  AMS, 2017, proof of Theorem 14.14, pp. 211–212, (14.24)–(14.27): the coloring
  setting, estimator, bias scale and prescribed sample size.
- S. Arunachalam, V. Havlíček, G. Nannicini, K. Temme, and P. Wocjan,
  *Simpler (Classical) and Faster (Quantum) Algorithms for Gibbs Partition Functions*,
  Quantum, 2022, [arXiv:2009.11270v5](https://arxiv.org/abs/2009.11270v5), §2.3,
  Theorem 2.1 (Dyer–Frieze product estimation for independent variables).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace MathlibExt.Probability.ProductEstimator

/-- Let `n, q ≥ 1`, `0 < ε ≤ 1`, `η > 0`, and `a = ⌈27qn/(ηε²)⌉`. Each stage has `a`
measurable Boolean trials with a common stage success probability `p_i ∈ [0,1]`, and all
trials in all stages are jointly independent. If `r_i ≥ 1/(e q)` and
`|p_i - r_i| ≤ ε/(6 e q n)`, then the product of the stage success fractions lies in
`[(1 - ε) ∏ i, r_i, (1 + ε) ∏ i, r_i]` with probability at least `1 - η`.
The lower bound is read in `ℝ≥0∞`, so it is zero if `η ≥ 1`. -/
theorem_wanted concentration_of_independent_bernoulli_trials
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n q a : ℕ} (hn : 0 < n) (hq : 0 < q) {ε η : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (hη : 0 < η)
    (ha : a = ⌈27 * (q : ℝ) * (n : ℝ) / (η * ε ^ 2)⌉₊)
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

end MathlibExt.Probability.ProductEstimator
