/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Moments.Variance
public import MathlibExt.Probability.RandomWalkTailMeasurability

/-! # Correlated errors when fitting cumulative incidence -/

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Probability.RandomWalkTailMeasurability (randomWalkPartialSum)

namespace WantedExt.Biology.CorrelatedCumulativeIncidence

/-- Independent, square-integrable per-period errors `Y u` on a probability space, with
positive variances `v u`, accumulate into errors `Z t` whose variance is the sum of the first
`t` period variances. For `0 < s < t`, their covariance is the earlier cumulative variance,
and their population correlation is the square root of the ratio of cumulative variances.
This correlation is positive, and the two cumulative errors are dependent.

With constant positive period variance `v₀`, cumulative variance is `t * v₀`, consecutive
correlation at `t ≥ 2` is `sqrt ((t - 1) / t)`, and consecutive correlation tends to `1`.
Lean index `0` denotes the first reporting period: `Z t` sums indices `0, …, t - 1`.
Square integrability supplies finite second moments; no centering or identical-distribution
assumption is imposed. Population correlation is covariance divided by the product of
standard deviations. Positive horizons keep those standard deviations nonzero.

The dependence rules out treating cumulative errors as independent, identically distributed
errors. The source discusses overconfident parameter intervals and hidden lack of fit for
epidemic fits using that misspecified error model.

Source: A. A. King, M. Domenech de Cellès, F. M. G. Magpantay and P. Rohani,
"Avoidable errors in the modelling of outbreaks of emerging pathogens, with special reference
to Ebola", Proceedings of the Royal Society B (2015), §2 and §5(b),
https://doi.org/10.1098/rspb.2015.0347. -/
public theorem_wanted correlatedCumulativeIncidence {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : ℕ → Ω → ℝ) (v : ℕ → ℝ)
    (hLp : ∀ u, MemLp (Y u) 2 μ) (hIndep : iIndepFun Y μ)
    (hVar : ∀ u, variance (Y u) μ = v u) (hv : ∀ u, 0 < v u) :
    let Z := randomWalkPartialSum Y
    let V := fun n => ∑ u ∈ Finset.range n, v u
    let corr := fun s t => covariance (Z s) (Z t) μ /
      (Real.sqrt (variance (Z s) μ) * Real.sqrt (variance (Z t) μ))
    (∀ t : ℕ, variance (Z t) μ = V t) ∧
    (∀ s t : ℕ, 0 < s → s < t →
      covariance (Z s) (Z t) μ = variance (Z s) μ ∧
      corr s t = Real.sqrt (V s / V t) ∧
      0 < corr s t ∧ ¬ IndepFun (Z s) (Z t) μ) ∧
    (∀ v₀ : ℝ, 0 < v₀ → (∀ u, v u = v₀) →
      (∀ t : ℕ, variance (Z t) μ = (t : ℝ) * v₀) ∧
      (∀ t : ℕ, 2 ≤ t →
        corr (t - 1) t = Real.sqrt (((t : ℝ) - 1) / (t : ℝ))) ∧
      Tendsto (fun t : ℕ => corr (t - 1) t) atTop (𝓝 (1 : ℝ)))

end WantedExt.Biology.CorrelatedCumulativeIncidence
