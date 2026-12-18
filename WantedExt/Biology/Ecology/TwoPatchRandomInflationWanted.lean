/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Domains.Biology.Ecology.TwoPatchRandomInflation
public import Domains.Biology.Ecology.TwoPatchRandomInflationTendstoLogDivRandomSwitchingRate

/-!
# Inflation in the two-patch model with random switching

The two-patch model of `Domains.Biology.Ecology.TwoPatchPeriodicInflation`, with growth rates
`u(t) - ε` and `-u(t) - ε` and symmetric dispersal rate `m > 0`, is driven here by random signals.
In the first model the signal `u = ±1` switches after independent durations with a common law `μ` on
`[0, ∞)` with finite mean and `μ {0} = 0`; in the second, every `T > 0` units of time each patch
independently draws its growth rate, `1 - ε` with probability `pᵢ ∈ (0, 1)` and `-(1 + ε)`
otherwise. For `0 ≤ ε ≤ 1`, Benaïm, Lobry, Sari and Strickler prove that the growth rate of both
densities then exists almost surely, for positive initial densities. For the first model they give
it as the average `randomSwitchingRate` of their equation (42), with the stationary law of the
log-ratio `V = (1/2) log (x₁ / x₂)` at the starts of the phases with `u = 1`. For the second, with
`χ = p₁ (1 - p₂) + p₂ (1 - p₁) + p₁ + p₂ - 1 - ε`, there is no inflation for any `m > 0` and `T > 0`
when `χ < 0`; when `χ > 0` there is `m* > 0` such that every `m ∈ (0, m*)` gives inflation for all
large `T`; they leave the case `χ = 0` open. These results are stated here as wanted, for
`0 < ε < 1`. The slow-switching limit of the first model, for `m > 0` (their Proposition 2.13), is
proved in `Domains.Biology.Ecology.TwoPatchRandomInflation`.

## Main definitions

* `durationSignal S t`: the signal switching after the real durations `S₀, S₁, …`.
* `IsStationaryLogRatioLaw m μ ν`: `ν` is a probability law of the log-ratio on
  `[-(1/2) arsinh (1/m), (1/2) arsinh (1/m)]` that one cycle of two phases, with durations of
  law `μ`, maps to itself.

## Main statements (wanted)

* `tendsto_log_div_randomSwitchingRate`: for `0 < ε < 1`, `m > 0` and i.i.d. durations of a law
  on `[0, ∞)` with finite mean and no atom at `0`, the stationary law is unique and the growth
  rate of both densities is almost surely `randomSwitchingRate ε m μ ν`, for positive initial
  densities.
* `randomChoice_growthRate`: for `0 < ε < 1`, `p₁, p₂ ∈ (0, 1)` and random choices of the growth
  rates, the almost sure growth rate `Λ(m, T)` of both densities exists for all `m, T > 0`, for
  positive initial densities; when `χ < 0` it is negative for all `m, T > 0`, and when `χ > 0`
  there is `m* > 0` such that it is positive for every `m ∈ (0, m*)` and all large `T`.

## References

* M. Benaïm, C. Lobry, T. Sari and E. Strickler, *Untangling the role of temporal and spatial
  variations in persistence of populations*, Theoretical Population Biology 154 (2023), 1–26,
  https://doi.org/10.1016/j.tpb.2023.07.003; numbering of arXiv:2111.12633v2: Section 2.4,
  Lemmas 2.11 and 2.14 and Propositions 2.12, 2.15 and 2.16.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.TwoPatchRandomInflationWanted

open MeasureTheory ProbabilityTheory Filter Topology Set
open Domains.Biology.Ecology.TwoPatchPeriodicInflation (IsTwoPatchSolution)
open Domains.Biology.Ecology.TwoPatchRandomInflation (logRatioFlow randomSwitchingRate)

/-- **Inflation of the two-patch model under random choices of the growth rates.** Let
`0 < ε < 1` and `p₁, p₂ ∈ (0, 1)`, and let `z₁ⁿ` and `z₂ⁿ` (`n ≥ 0`) be independent random
variables with values in `{-1, 1}` on a probability space, with `P(z₁ⁿ = 1) = p₁` and
`P(z₂ⁿ = 1) = p₂`. For `T > 0`, on `[nT, (n + 1)T)` the first patch has growth rate `z₁ⁿ - ε`
and the second `z₂ⁿ - ε`. There is `Λ(m, T)` such that, for all `m > 0`, `T > 0` and initial
values with `x₁(0) > 0` and `x₂(0) > 0`, almost surely the model has a solution with that
initial value, and every such solution has `(1/t) log x₁(t) → Λ(m, T)` and
`(1/t) log x₂(t) → Λ(m, T)` as `t → ∞`. With `χ = p₁ (1 - p₂) + p₂ (1 - p₁) + p₁ + p₂ - 1 - ε`:
if `χ < 0`, then `Λ(m, T) < 0` for all `m > 0` and `T > 0`; if `χ > 0`, there is `m* > 0` such
that for every `m ∈ (0, m*)` there is `T*` with `Λ(m, T) > 0` for all `T ≥ T*`.

Benaïm, Lobry, Sari and Strickler state the limit of `U(t) / t` with
`U = (1/2) log (x₁ x₂)` (their Proposition 2.15) and do not treat the case `χ = 0`.

Source: Benaïm, Lobry, Sari and Strickler (2023), Lemma 2.14 and Propositions 2.15 and 2.16. -/
public theorem_wanted randomChoice_growthRate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε p₁ p₂ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) {z₁ z₂ : ℕ → Ω → ℝ}
    (hmeas : ∀ n, Measurable (z₁ n) ∧ Measurable (z₂ n)) (hind : iIndepFun (Sum.elim z₁ z₂) P)
    (hval : ∀ n ω, (z₁ n ω = 1 ∨ z₁ n ω = -1) ∧ (z₂ n ω = 1 ∨ z₂ n ω = -1))
    (hp : ∀ n, P {ω | z₁ n ω = 1} = ENNReal.ofReal p₁ ∧
      P {ω | z₂ n ω = 1} = ENNReal.ofReal p₂) :
    ∃ Λ : ℝ → ℝ → ℝ,
      (∀ m T, 0 < m → 0 < T → ∀ x₀ : ℝ × ℝ, 0 < x₀.1 → 0 < x₀.2 → ∀ᵐ ω ∂P,
        (∃ x : ℝ → ℝ × ℝ, IsTwoPatchSolution (fun t => z₁ ⌊t / T⌋₊ ω - ε)
            (fun t => z₂ ⌊t / T⌋₊ ω - ε) m x ∧ x 0 = x₀) ∧
        ∀ x : ℝ → ℝ × ℝ,
          IsTwoPatchSolution (fun t => z₁ ⌊t / T⌋₊ ω - ε) (fun t => z₂ ⌊t / T⌋₊ ω - ε) m x →
            x 0 = x₀ →
            Tendsto (fun t => Real.log (x t).1 / t) atTop (𝓝 (Λ m T)) ∧
              Tendsto (fun t => Real.log (x t).2 / t) atTop (𝓝 (Λ m T))) ∧
      (p₁ * (1 - p₂) + p₂ * (1 - p₁) + p₁ + p₂ - 1 - ε < 0 →
        ∀ m T, 0 < m → 0 < T → Λ m T < 0) ∧
      (0 < p₁ * (1 - p₂) + p₂ * (1 - p₁) + p₁ + p₂ - 1 - ε →
        ∃ mstar, 0 < mstar ∧ ∀ m, 0 < m → m < mstar → ∃ Tstar, ∀ T, Tstar ≤ T → 0 < Λ m T)

end WantedExt.Biology.Ecology.TwoPatchRandomInflationWanted
