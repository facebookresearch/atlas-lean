/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section

open MeasureTheory
open scoped BigOperators MeasureTheory

namespace MathlibExt.Economics.NewKeynesianPhillipsCurveWanted

noncomputable def lambdaPC (β θ : ℝ) : ℝ :=
  (1 - θ) * (1 - β * θ) / θ

/-- **New Keynesian Phillips curve from Calvo staggered pricing.** In a discrete-time economy with
discount factor `β ∈ (0, 1)` and Calvo price-stickiness parameter `θ ∈ (0, 1)`, let `p` be the log
aggregate price index, `π` inflation with `πₜ = pₜ - pₜ₋₁`, `pStar` the log optimal reset price, and
`mc` the log-deviation of real marginal cost. Time-`t` information is the sub-σ-algebra `m t` of a
probability space with probability measure `μ`, so `μ[· | m t]` is the conditional expectation `𝔼ₜ`.
Fix a date `t ≥ 1`. Assume the inflation identity and both log-linearized Calvo equations at every
date `s ≥ 1`, written here at `t`: the aggregate price-index law of motion
`πₜ = (1 - θ) (p*ₜ - pₜ₋₁)` and the optimal reset-price recursion
`p*ₜ - pₜ₋₁ = (1 - βθ) ∑ₖ (βθ)ᵏ 𝔼ₜ[mcₜ₊ₖ + pₜ₊ₖ - pₜ₋₁]`, with a constant `M` such that
`𝔼ₜ[|mcₜ₊ₖ|] ≤ M` and `𝔼ₜ[|πₜ₊ₖ|] ≤ M` almost surely for every `k ≥ 0`. Eliminating `p*ₜ - pₜ₋₁`
gives the marginal-cost New Keynesian Phillips curve `πₜ = β 𝔼ₜ[πₜ₊₁] + λ mcₜ` with
`λ = (1 - θ) (1 - βθ) / θ > 0`, and when `mcₜ = Θ xₜ` with `Θ > 0` the output-gap form
`πₜ = β 𝔼ₜ[πₜ₊₁] + κ xₜ` with `κ = λ Θ > 0`.

All four processes are integrable at every date; for the chosen `t`, `pₛ`, `πₛ` and
`mcₛ` with `s ≤ t` are `m t`-measurable (known at `t`); the filtration is increasing;
every identity holds almost surely. These are the standard measure-theoretic backing
for the page's `𝔼ₜ` and `a.s.`; linearity and the law of iterated expectations are
properties of `MeasureTheory.condExp`, not hypotheses.

Sources: M. Woodford, Interest and Prices, Princeton University Press, 2003,
https://doi.org/10.2307/j.ctv30pnvmf, Chapter 3, Section 2.1 (pp. 177–188);
R. Clarida, J. Galí and M. Gertler, "The Science of Monetary Policy: A New Keynesian
Perspective", Journal of Economic Literature 37(4):1661–1707, 1999,
https://doi.org/10.1257/jel.37.4.1661, Section 2 (Equation (2.2), p. 1665);
G. A. Calvo, "Staggered prices in a utility-maximizing framework", Journal of Monetary
Economics 12(3):383–398, 1983, https://doi.org/10.1016/0304-3932(83)90060-0,
Sections 2–3 (pp. 384–392, continuous-time origin). -/
theorem_wanted newKeynesianPhillipsCurve
    {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : ℕ → MeasurableSpace Ω)
    (β θ : ℝ) (hβ : β ∈ Set.Ioo 0 1) (hθ : θ ∈ Set.Ioo 0 1)
    (p π pStar mc : ℕ → Ω → ℝ)
    (t : ℕ) (ht : 1 ≤ t)
    (hm_le : ∀ s, m s ≤ m₀)
    (hm_mono : Monotone m)
    (hint_p : ∀ s, Integrable (p s) μ)
    (hint_π : ∀ s, Integrable (π s) μ)
    (hint_pStar : ∀ s, Integrable (pStar s) μ)
    (hint_mc : ∀ s, Integrable (mc s) μ)
    (hadapt_p : ∀ s ≤ t, StronglyMeasurable[m t] (p s))
    (hadapt_π : ∀ s ≤ t, StronglyMeasurable[m t] (π s))
    (hadapt_mc : ∀ s ≤ t, StronglyMeasurable[m t] (mc s))
    (hπ : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, π s ω = p s ω - p (s - 1) ω)
    (hprice : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ,
      π s ω = (1 - θ) * (pStar s ω - p (s - 1) ω))
    (hreset : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, pStar s ω - p (s - 1) ω
      = (1 - β * θ) * ∑' k : ℕ, (β * θ) ^ k
        * μ[fun ω => mc (s + k) ω + p (s + k) ω - p (s - 1) ω | m s] ω)
    (M : ℝ)
    (hmc_bdd : ∀ k, ∀ᵐ ω ∂μ, μ[fun ω => |mc (t + k) ω| | m t] ω ≤ M)
    (hπ_bdd : ∀ k, ∀ᵐ ω ∂μ, μ[fun ω => |π (t + k) ω| | m t] ω ≤ M) :
    (∀ᵐ ω ∂μ, π t ω = β * μ[π (t + 1) | m t] ω + lambdaPC β θ * mc t ω)
      ∧ 0 < lambdaPC β θ
      ∧ ∀ Θ : ℝ, ∀ x : Ω → ℝ, 0 < Θ → (∀ᵐ ω ∂μ, mc t ω = Θ * x ω) →
        (∀ᵐ ω ∂μ, π t ω
          = β * μ[π (t + 1) | m t] ω + (lambdaPC β θ * Θ) * x ω)
        ∧ 0 < lambdaPC β θ * Θ

end MathlibExt.Economics.NewKeynesianPhillipsCurveWanted
