/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.Process.Adapted

public section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace WantedExt.ComputerScience

/-- Tsitsiklis's almost-sure boundedness theorem for asynchronous stochastic approximation
in `ℝⁿ`, under Assumptions 1–3 and 6. The filtration represents the history: the iterates
and step sizes are adapted, the read times are measurable at the current time, and the noise
is measurable at the next time. Steps lie in `[0, 1]`, reads are nonfuture and eventually
refreshed, and the squared-step sums have a deterministic bound. The deterministic noise
constants are nonnegative. Conditional centering is expressed by equality of the conditional
Lebesgue expectations of the positive and negative parts; the conditional second-moment
bound makes these finite almost surely, without requiring unconditional integrability.

The product norm of `fun i => y i / v i` is `maxᵢ |y i| / v i` for positive `v`.
The product norm of `fun s : Fin (t + 1) => x s ω` is the running unweighted coordinate
maximum through time `t`. The bound in the conclusion may depend on the sample path.

Source: J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*,
Machine Learning 16 (1994), 185–202, Assumptions 1–3 and 6 (pp. 188–189), Theorem 1 (p. 189),
https://www.mit.edu/~jnt/Papers/J052-94-jnt-q.pdf. -/
theorem_wanted ae_bounded_asynchronous_stochasticApproximation
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (n : ℕ)
    (F : (Fin n → ℝ) → Fin n → ℝ)
    (α w : Fin n → ℕ → Ω → ℝ)
    (τ : Fin n → Fin n → ℕ → Ω → ℕ)
    (x : ℕ → Ω → Fin n → ℝ)
    (A B : ℝ≥0) (C : ℝ)
    (hx : ∀ t ω i, x (t + 1) ω i = x t ω i + α i t ω *
      (F (fun j => x (τ i j t ω) ω j) i - x t ω i + w i t ω))
    (hτ_le : ∀ i j t ω, τ i j t ω ≤ t)
    (hτ_refresh : ∀ᵐ ω ∂μ, ∀ i j, Tendsto (fun t => τ i j t ω) atTop atTop)
    (hx_history : StronglyAdapted ℱ x)
    (hα_history : ∀ i, StronglyAdapted ℱ (α i))
    (hτ_history : ∀ i j t, Measurable[ℱ t] (τ i j t))
    (hw_history : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t))
    (hα01 : ∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ i,
      Tendsto (fun k => ∑ t ∈ Finset.range k, α i t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ i k, ∑ t ∈ Finset.range k, α i t ω ^ 2 ≤ C)
    (hw_centered : ∀ i t,
      μ⁻[fun ω => ENNReal.ofReal (w i t ω) | ℱ t] =ᵐ[μ]
        μ⁻[fun ω => ENNReal.ofReal (-w i t ω) | ℱ t])
    (hw_secondMoment : ∀ i t,
      μ⁻[fun ω => ENNReal.ofReal (w i t ω ^ 2) | ℱ t] ≤ᵐ[μ]
        fun ω => ENNReal.ofReal ((A : ℝ) + (B : ℝ) *
          ‖fun s : Fin (t + 1) => x s ω‖ ^ 2))
    (v : Fin n → ℝ) (β D : ℝ)
    (hv : ∀ i, 0 < v i) (hβ_nonneg : 0 ≤ β) (hβ_lt_one : β < 1) (hD : 0 ≤ D)
    (hF_growth : ∀ y, ‖fun i => F y i / v i‖ ≤ β * ‖fun i => y i / v i‖ + D) :
    ∀ᵐ ω ∂μ, ∃ K : ℝ, ∀ t i, |x t ω i| ≤ K

end WantedExt.ComputerScience
