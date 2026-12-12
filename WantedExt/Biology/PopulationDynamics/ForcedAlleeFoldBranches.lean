/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.ForcedAlleeLyapunovGap

/-!
# Continuous-time Lyapunov gap at a forced Allee fold

Theorem 1 uses the limit as real time tends to infinity in (18), before taking the one-sided
limit in the mortality parameter in (9). The target below asserts the existence of the former
limits as part of the conclusion, not as a hypothesis. `ForcedAllee.System.lyapunovGap` proves
the parameter limits and signs for time-one means of regular extremal representatives.
-/

@[expose] public section

open Filter MeasureTheory Set SkewProduct Topology
open scoped NNReal

namespace ForcedAllee

/-- **Continuous-time Lyapunov gap at a forced Allee fold.**
Assume a probability base and the solution cocycle for the Allee equation with forcing (3) or (4).
Assume `r > 0`, `0 < S < K`, and `κ ≥ 0`.
Put `b=(r/K²)((K-S)/2)²` and `γ=((K+S)/(K-S))²/9`. Assume `κ < b(1-γ)`.
Assume the critical parameter `c` lies in `[b(1-γ),b+1]`.
Assume that just below and at `c` the specified lower and upper graphs are invariant and extremal
among invariant graphs in the positive strip `[(K+S)/3,2(K+S)/3]`.
Assume they are uniformly separated a.e. for each nearby subcritical parameter.
Assume no invariant graph exists in the strip for parameters sufficiently close above `c`.
Assume the critical graphs agree a.e., or are strictly ordered a.e. and measurably pinched:
each positive gap tolerance is met on a set of positive measure.
Then each branch has a finite continuous-time exponent, both near the fold from below and at `c`:
its time-`t` log fibre derivative, averaged over the base and divided by `t`, tends to that rate
as real time tends to infinity. Both rates converge from the left to their critical values.
At a non-smooth fold the upper (stable) critical rate is strictly negative and the lower
(unstable) critical rate is strictly positive. At a smooth fold both rates are zero.
Sources: Remo, Fuhrmann and Jäger, *On the effect of forcing on fold bifurcations and
early-warning signals in population dynamics*, (2)–(9), (18), Theorems 1 and 4.1,
arXiv:1904.06507v2; Nonlinearity 35 (2022), 6485–6527, doi:10.1088/1361-6544/ac98ee. -/
theorem_wanted System.continuousTimeLyapunovGap {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {r K S κ c : ℝ} (M : System Ω μ r K S κ)
    (lo hi : ℝ → Ω → ℝ) (hr : 0 < r) (hS : 0 < S) (hK : S < K) (hκ : 0 ≤ κ) :
    let b := r / K ^ 2 * ((K - S) / 2) ^ 2
    let γ := (1 / 9 : ℝ) * ((K + S) / (K - S)) ^ 2
    let I := fun _ : Ω ↦ Icc ((K + S) / 3) (2 * (K + S) / 3)
    κ < b * (1 - γ) → c ∈ Icc (b * (1 - γ)) (b + 1) →
    (∀ᶠ β in 𝓝[≤] c, IsInvariantGraphIn μ M.base (M.fibre β) I (lo β) ∧
      IsInvariantGraphIn μ M.base (M.fibre β) I (hi β) ∧
      ∀ ψ, IsInvariantGraphIn μ M.base (M.fibre β) I ψ →
        ∀ᵐ θ ∂μ, lo β θ ≤ ψ θ ∧ ψ θ ≤ hi β θ) →
    (∀ᶠ β in 𝓝[<] c, ∃ δ > (0 : ℝ), ∀ᵐ θ ∂μ, lo β θ + δ ≤ hi β θ) →
    (∀ᶠ β in 𝓝[>] c, ¬ ∃ ψ, IsInvariantGraphIn μ M.base (M.fibre β) I ψ) →
    (lo c =ᵐ[μ] hi c ∨ ((∀ᵐ θ ∂μ, lo c θ < hi c θ) ∧
      ∀ ε > (0 : ℝ), 0 < μ {θ | hi c θ - lo c θ < ε})) →
    let hasRate (β : ℝ) (φ : Ω → ℝ) (a : ℝ) := Tendsto
      (fun t : ℝ≥0 ↦ (∫ θ, Real.log ‖deriv (M.fibre β t θ) (φ θ)‖ ∂μ) / (t : ℝ)) atTop (𝓝 a)
    ∃ stable unstable : ℝ → ℝ,
      (∀ᶠ β in 𝓝[<] c, hasRate β (hi β) (stable β) ∧ hasRate β (lo β) (unstable β)) ∧
      hasRate c (hi c) (stable c) ∧ hasRate c (lo c) (unstable c) ∧
      Tendsto stable (𝓝[<] c) (𝓝 (stable c)) ∧ Tendsto unstable (𝓝[<] c) (𝓝 (unstable c)) ∧
      ((∀ᵐ θ ∂μ, lo c θ < hi c θ) → stable c < 0 ∧ 0 < unstable c) ∧
      (lo c =ᵐ[μ] hi c → stable c = 0 ∧ unstable c = 0)

end ForcedAllee
