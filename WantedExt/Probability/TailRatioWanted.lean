/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.Instances.EReal.Lemmas

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace WantedExt.Probability.TailRatio

/-- For a measurable, square-integrable real random variable `z` on a probability space with
positive standard deviation `σ = Real.sqrt (variance z μ)`, the tail ratio and tail-risk predicate
are a pair `(r, exhibitsTailRisks)`. For every positive real threshold `τ`, put
`p = Pr(z < E[z] - τ * σ)` and `Φ = cdf (gaussianReal 0 1)`. The defining conditions are
`r τ = log p / log Φ(-τ)` when `p ≠ 0`, `r τ = +∞` when `p = 0`, and
`exhibitsTailRisks ↔ r τ → 0` as `τ → +∞` through positive real thresholds.
The ratio takes values in `EReal`; finite logarithmic quotients are embedded from `ℝ`.
Square integrability explicitly records finiteness of the second moment and standard deviation.

Source: D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi,
"Microeconomic origins of macroeconomic tail risks", American Economic Review 107(1):54–108,
2017, https://doi.org/10.1257/aer.20151086, Section II.A, equation (4) and Definitions 1–2. -/
public def_wanted tailRatio {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (z : Ω → ℝ)
    (hz : Measurable z) (hz₂ : MemLp z 2 μ)
    (hσ : 0 < Real.sqrt (variance z μ)) :
    {d : (Set.Ioi (0 : ℝ) → EReal) × Prop //
      (∀ τ : Set.Ioi (0 : ℝ),
        let p := μ {ω | z ω < (∫ ω, z ω ∂μ) - τ.1 * Real.sqrt (variance z μ)}
        (p = 0 → d.1 τ = ⊤) ∧
        (p ≠ 0 → d.1 τ =
          ((Real.log p.toReal / Real.log (cdf (gaussianReal 0 1) (-τ.1)) : ℝ) : EReal))) ∧
      (d.2 ↔ Tendsto d.1 atTop (𝓝 (0 : EReal)))}

end WantedExt.Probability.TailRatio
