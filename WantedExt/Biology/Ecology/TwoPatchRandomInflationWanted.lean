/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Domains.Biology.Ecology.TwoPatchPeriodicInflation

/-!
# Inflation in the two-patch model with random switching

The two-patch model of `Domains.Biology.Ecology.TwoPatchPeriodicInflation`, with growth rates
`u(t) - ε` and `-u(t) - ε` and symmetric dispersal rate `m`, is driven here by random signals.
In the first model the signal `u = ±1` switches after independent, identically distributed
durations; in the second, every `T` units of time each patch independently draws its growth
rate, `1 - ε` with probability `pᵢ` and `-(1 + ε)` otherwise. Benaïm, Lobry, Sari and Strickler
prove that the growth rate exists almost surely, give it as an average over the stationary laws
of the log-ratio `V = (1/2) log (x₁ / x₂)` at the switching times, show that it tends to the
frozen rate `√(1 + m²) - m - ε` as the mean duration tends to infinity, and characterise
inflation under random choices by the sign of
`χ = p₁ (1 - p₂) + p₂ (1 - p₁) + p₁ + p₂ - 1 - ε`. These results are stated here as wanted.

## Main definitions

* `durationSignal S t`: the signal switching after the durations `S n`.
* `logRatioFlow m u s v`: the log-ratio `V` along one phase of the model.
* `IsStationaryLogRatioLaw m μ ν`: `ν` is a stationary law of the log-ratio at the start of
  the phases with `u = 1`, for durations of law `μ`.
* `randomSwitchingRate ε m μ ν`: the average growth rate over the stationary laws.

## References

* M. Benaïm, C. Lobry, T. Sari and E. Strickler, *Untangling the role of temporal and spatial
  variations in persistence of populations*, Theoretical Population Biology 154 (2023), 1–26,
  https://doi.org/10.1016/j.tpb.2023.07.003; numbering of arXiv:2111.12633v2: Section 2.4,
  Lemmas 2.11 and 2.14 and Propositions 2.12, 2.13, 2.15 and 2.16.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.TwoPatchRandomInflationWanted

open MeasureTheory ProbabilityTheory Filter Topology Set
open Domains.Biology.Ecology.TwoPatchPeriodicInflation (IsTwoPatchSolution phaseFlow)

open scoped Classical in
/-- **Switching signal of the two-patch model with random switching times.** For durations
`S : ℕ → ℝ`, the signal at time `t` is `1` if `S 0 + ⋯ + S (2j - 1) ≤ t < S 0 + ⋯ + S (2j)` for
some `j : ℕ` (the empty sum being `0`), and `-1` otherwise.

Source: Benaïm, Lobry, Sari and Strickler (2023), Section 2.4.1, with their durations
`S₁, S₂, …` written here `S 0, S 1, …`. -/
noncomputable def durationSignal (S : ℕ → ℝ) (t : ℝ) : ℝ :=
  if ∃ j : ℕ, ∑ k ∈ Finset.range (2 * j), S k ≤ t ∧ t < ∑ k ∈ Finset.range (2 * j + 1), S k
  then 1 else -1

/-- **Log-ratio flow of one phase of the two-patch model.** For reals `m`, `u`, `s` and `v`,
`logRatioFlow m u s v = (1/2) log (y₁ / y₂)` for `(y₁, y₂) = phaseFlow 0 m u s (eᵛ, e⁻ᵛ)`, with
`x / 0` read as `0`, `log x` read as `log |x|` for `x < 0`, and `log 0` read as `0`.

In the variables `U = (1/2) log (x₁ x₂)` and `V = (1/2) log (x₁ / x₂)` of Benaïm, Lobry, Sari and
Strickler (their equation (9)), this is the coordinate `V` at time `s` of the phase flow started
at `U = 0`, `V = v`; for `u = 1` and `u = -1` they write it `φ⁺_s(v)` and `φ⁻_s(v)`.

Source: Benaïm, Lobry, Sari and Strickler (2023), Sections 2.2 and 2.3.2. -/
noncomputable def logRatioFlow (m u s v : ℝ) : ℝ :=
  Real.log ((phaseFlow 0 m u s (Real.exp v, Real.exp (-v))).1 /
    (phaseFlow 0 m u s (Real.exp v, Real.exp (-v))).2) / 2

/-- **Stationary log-ratio law of the two-patch model with random switching times.** For a
real `m` and a measure `μ` on `ℝ`, a measure `ν` on `ℝ` is stationary when it is a probability
measure, gives measure `0` to the complement of the interval
`[-(1/2) arsinh (1/m), (1/2) arsinh (1/m)]`, and equals the image of `(ν ⊗ μ) ⊗ μ` under
`((v, s), s') ↦ φ⁻_{s'}(φ⁺_s(v))`, where `φ⁺ = logRatioFlow m 1` and `φ⁻ = logRatioFlow m (-1)`,
with `1 / 0` read as `0`.

Benaïm, Lobry, Sari and Strickler obtain such a law, for `m > 0` and durations of law `μ`, as the
limit law `V∞⁻` of the log-ratio after an even number of switches, which lies in
`[V_m⁻, V_m⁺]` with `V_m^± = ±(1/2) arsinh (1/m)` (their Lemma 2.11 and equation (20)).

Source: Benaïm, Lobry, Sari and Strickler (2023), Lemma 2.11 and Appendix H. -/
def IsStationaryLogRatioLaw (m : ℝ) (μ ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure ν ∧
    ν (Icc (-(Real.arsinh (1 / m) / 2)) (Real.arsinh (1 / m) / 2))ᶜ = 0 ∧
    ν = ((ν.prod μ).prod μ).map fun p => logRatioFlow m (-1) p.2 (logRatioFlow m 1 p.1.2 p.1.1)

/-- **Growth rate of the two-patch model with random switching times.** For reals `ε`, `m` and
measures `μ`, `ν` on `ℝ`, let `φᵘ = logRatioFlow m u`, let `ν⁺` be the image of `ν ⊗ μ` under
`(v, s) ↦ φ⁺_s(v)`, and let `g u w s = ∫₀ˢ m (cosh (2 φᵘ_r(w)) - 1) dr`. Then
`randomSwitchingRate ε m μ ν = (∫∫ g 1 v s dμ(s) dν(v) + ∫∫ g (-1) w s dμ(s) dν⁺(w)) /
(2 ∫ s dμ(s)) - ε`, with Bochner integrals (the integral of a non-integrable function read as
`0`) and `x / 0` read as `0`.

Benaïm, Lobry, Sari and Strickler define this rate, `Δ(ε, m, μ)`, for `ν` the law of `V∞⁻`, for
`ν⁺` that of `V∞⁺` and for `μ` the law of the durations (their equation (42)).

Source: Benaïm, Lobry, Sari and Strickler (2023), equation (42) and Proposition 2.12. -/
noncomputable def randomSwitchingRate (ε m : ℝ) (μ ν : Measure ℝ) : ℝ :=
  ((∫ v, ∫ s, (∫ r in (0 : ℝ)..s, m * (Real.cosh (2 * logRatioFlow m 1 r v) - 1)) ∂μ ∂ν) +
      (∫ w, ∫ s, (∫ r in (0 : ℝ)..s, m * (Real.cosh (2 * logRatioFlow m (-1) r w) - 1)) ∂μ
        ∂((ν.prod μ).map fun p => logRatioFlow m 1 p.2 p.1))) /
    (2 * ∫ s, s ∂μ) - ε

/-- **Almost sure growth rate of the two-patch model with random switching times.** Let
`0 < ε < 1` and `m > 0`, and let the durations `S n` be independent and identically
distributed under a probability measure `P`, with `S 0 ≥ 0` almost surely, `S 0` integrable and
`P (S 0 = 0) = 0`; let `μ` be the law of `S 0`. Then there is exactly one stationary log-ratio law
`ν` (`IsStationaryLogRatioLaw m μ ν`, which includes concentration on
`[-(1/2) arsinh (1/m), (1/2) arsinh (1/m)]`), and for every initial value `x₀` with `x₀.1 > 0` and
`x₀.2 > 0`, almost surely every solution `x` of the two-patch model with growth rates
`u(t) - ε` and `-u(t) - ε`, where `u = durationSignal S`, with `x 0 = x₀` has
`(1/t) log x₁(t) → randomSwitchingRate ε m μ ν` and `(1/t) log x₂(t) → randomSwitchingRate ε m μ ν`
as `t → ∞`.

Benaïm, Lobry, Sari and Strickler take a law `μ` on `[0, ∞)` with finite mean and `μ {0} = 0`,
and state the limit of `U(t) / t` with `U = (1/2) log (x₁ x₂)` (their Proposition 2.12).

Source: Benaïm, Lobry, Sari and Strickler (2023), Remark 1, Lemma 2.11, Proposition 2.12 and
Appendices H and I. -/
public theorem_wanted tendsto_log_div_randomSwitchingRate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε m : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hm : 0 < m)
    {S : ℕ → Ω → ℝ} (hS : ∀ n, Measurable (S n)) (hind : iIndepFun S P)
    (hident : ∀ n, IdentDistrib (S n) (S 0) P P) (hnonneg : ∀ᵐ ω ∂P, 0 ≤ S 0 ω)
    (hint : Integrable (S 0) P) (hzero : P {ω | S 0 ω = 0} = 0) :
    ∃ ν : Measure ℝ, IsStationaryLogRatioLaw m (P.map (S 0)) ν ∧
      (∀ ν' : Measure ℝ, IsStationaryLogRatioLaw m (P.map (S 0)) ν' → ν' = ν) ∧
      ∀ x₀ : ℝ × ℝ, 0 < x₀.1 → 0 < x₀.2 → ∀ᵐ ω ∂P, ∀ x : ℝ → ℝ × ℝ,
        IsTwoPatchSolution (fun t => durationSignal (fun n => S n ω) t - ε)
            (fun t => -durationSignal (fun n => S n ω) t - ε) m x → x 0 = x₀ →
          Tendsto (fun t => Real.log (x t).1 / t) atTop
              (𝓝 (randomSwitchingRate ε m (P.map (S 0)) ν)) ∧
            Tendsto (fun t => Real.log (x t).2 / t) atTop
              (𝓝 (randomSwitchingRate ε m (P.map (S 0)) ν))

/-- **Slow random switching recovers the frozen growth rate of the two-patch model.** Let
`0 < ε < 1` and `m > 0`. For every family of probability measures `μ T` (`T > 0`) on `ℝ` with
`μ T (Iio 0) = 0`, `μ T {0} = 0`, integrable identity and mean `T`, and every family of
stationary log-ratio laws `ν T` (`IsStationaryLogRatioLaw m (μ T) (ν T)`),
`randomSwitchingRate ε m (μ T) (ν T) → √(1 + m²) - m - ε` as `T → ∞`; in particular, for
`m < (1 - ε²) / (2ε)`, `randomSwitchingRate ε m (μ T) (ν T) > 0` for all large `T`.

Source: Benaïm, Lobry, Sari and Strickler (2023), Proposition 2.13. -/
public theorem_wanted tendsto_randomSwitchingRate_atTop {ε m : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hm : 0 < m) {μ ν : ℝ → Measure ℝ}
    (hμ : ∀ T, 0 < T → IsProbabilityMeasure (μ T) ∧ μ T (Iio 0) = 0 ∧ μ T {0} = 0 ∧
      Integrable (fun s => s) (μ T) ∧ ∫ s, s ∂(μ T) = T)
    (hν : ∀ T, 0 < T → IsStationaryLogRatioLaw m (μ T) (ν T)) :
    Tendsto (fun T => randomSwitchingRate ε m (μ T) (ν T)) atTop (𝓝 (√(1 + m ^ 2) - m - ε)) ∧
      (m < (1 - ε ^ 2) / (2 * ε) → ∀ᶠ T in atTop, 0 < randomSwitchingRate ε m (μ T) (ν T))

/-- **Inflation of the two-patch model under random choices of the growth rates.** Let
`0 < ε < 1` and `p₁, p₂ ∈ (0, 1)`, and let `Z i n` (`i : Bool`, `n : ℕ`) be independent random
variables with values in `{-1, 1}` under a probability measure `P`, with
`P (Z false n = 1) = p₁` and `P (Z true n = 1) = p₂`. For `T > 0`, on `[nT, (n + 1)T)` the first
patch has growth rate `Z false n - ε` and the second `Z true n - ε`. There is `Λ(m, T)` such that,
for all `m > 0`, `T > 0` and initial values `x₀` with `x₀.1 > 0` and `x₀.2 > 0`, almost surely
every solution `x` with `x 0 = x₀` has `(1/t) log x₁(t) → Λ(m, T)` and `(1/t) log x₂(t) → Λ(m, T)`
as `t → ∞`. With `χ = p₁ (1 - p₂) + p₂ (1 - p₁) + p₁ + p₂ - 1 - ε`: if `χ < 0`, then
`Λ(m, T) < 0` for all `m > 0` and `T > 0`; if `χ > 0`, there is `m* > 0` such that for every
`m ∈ (0, m*)` there is `T*` with `Λ(m, T) > 0` for all `T ≥ T*`.

Benaïm, Lobry, Sari and Strickler state the limit of `U(t) / t` with
`U = (1/2) log (x₁ x₂)` (their Proposition 2.15) and do not treat the case `χ = 0`.

Source: Benaïm, Lobry, Sari and Strickler (2023), Lemma 2.14 and Propositions 2.15 and 2.16. -/
public theorem_wanted randomChoice_growthRate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε p₁ p₂ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hp₁ : p₁ ∈ Ioo 0 1)
    (hp₂ : p₂ ∈ Ioo 0 1) {Z : Bool → ℕ → Ω → ℝ} (hZ : ∀ i n, Measurable (Z i n))
    (hind : iIndepFun (fun k : Bool × ℕ => Z k.1 k.2) P)
    (hval : ∀ i n ω, Z i n ω = 1 ∨ Z i n ω = -1)
    (hp : ∀ n, P {ω | Z false n ω = 1} = ENNReal.ofReal p₁ ∧
      P {ω | Z true n ω = 1} = ENNReal.ofReal p₂) :
    ∃ Λ : ℝ → ℝ → ℝ,
      (∀ m T, 0 < m → 0 < T → ∀ x₀ : ℝ × ℝ, 0 < x₀.1 → 0 < x₀.2 → ∀ᵐ ω ∂P,
        ∀ x : ℝ → ℝ × ℝ,
          IsTwoPatchSolution (fun t => Z false ⌊t / T⌋₊ ω - ε) (fun t => Z true ⌊t / T⌋₊ ω - ε)
              m x → x 0 = x₀ →
            Tendsto (fun t => Real.log (x t).1 / t) atTop (𝓝 (Λ m T)) ∧
              Tendsto (fun t => Real.log (x t).2 / t) atTop (𝓝 (Λ m T))) ∧
      (p₁ * (1 - p₂) + p₂ * (1 - p₁) + p₁ + p₂ - 1 - ε < 0 →
        ∀ m T, 0 < m → 0 < T → Λ m T < 0) ∧
      (0 < p₁ * (1 - p₂) + p₂ * (1 - p₁) + p₁ + p₂ - 1 - ε →
        ∃ mstar, 0 < mstar ∧ ∀ m, 0 < m → m < mstar → ∃ Tstar, ∀ T, Tstar ≤ T → 0 < Λ m T)

end WantedExt.Biology.Ecology.TwoPatchRandomInflationWanted
