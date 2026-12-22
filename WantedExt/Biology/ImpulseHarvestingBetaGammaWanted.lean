/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.ImpulseHarvestingBetaGamma

/-! # Stochastic verification for impulse harvesting with a fixed fee -/

@[expose] public section

namespace ImpulseHarvesting

open Filter Set MeasureTheory
open scoped NNReal ENNReal Topology

/-- **Existence and payoff of a beta–gamma harvesting strategy.** For every positive initial
stock an admissible band exists. At or above the trigger it immediately resets to `γ`.
Only for `x < β`, the expected discounted jump count is `N = ψ(x)/(ψ(β) − ψ(γ))`;
the expected running payoff is `Rh(x) + N (Rh(γ) − Rh(β))`, and the total payoff adds
`N (∫γ^β k − c)` to that running payoff.

* The filtered Brownian space, locally Lipschitz coefficients with positive interior volatility,
  inaccessible endpoints and bounded continuous discount bounded away from zero satisfy
  `BandDiffusionData`. Neither a natural upper endpoint nor payoff unimodality is required.
* `0 < γ`.
* `γ < β`.
* `x > 0`.
* For the formulas only, `x < β` and `ψ` is the increasing discounted harmonic function.
* For the running reward only, `h` is continuous on positive stocks, bounded below there,
  and has finite expected absolute discounted reward at every positive uncontrolled start.
* For the total payoff only, `k` is integrable between reset and trigger and `c > 0`.

Sources: Zhesheng Liu and Mihail Zervos, *The solution to an impulse control problem motivated
by optimal harvesting*, J. Math. Anal. Appl. 542 (2025), 128809, arXiv:2403.17875v2,
Theorem 5, (48)–(50), and the renewal calculation (95). -/
public theorem_wanted band_payoff {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (U : ℝ → ℝ≥0 → Ω → ℝ)
    (b σ r : ℝ → ℝ) (hd : BandDiffusionData P F W U b σ r)
    (γ β x : ℝ) (hγ : 0 < γ) (hγβ : γ < β) (hx : 0 < x) :
    let band := fun ζ X ↦ Admissible P F W b σ r x ζ X ∧ FollowsBand P x γ β ζ X
    (∃ ζ X, band ζ X) ∧ ∀ ζ X, band ζ X →
      (β ≤ x → ∀ᵐ ω ∂P, ζ 0 ω = x - γ ∧ X 0 ω = γ) ∧
      (x < β → ∀ ψ, IsIncreasingHarmonic b σ r ψ →
        let N := ψ x / (ψ β - ψ γ)
        (∫⁻ ω, ∑' t, if preValue 0 ζ t ω < ζ t ω then
          ENNReal.ofReal (discount r X t ω) else 0 ∂P) = ENNReal.ofReal N ∧
        ∀ h : ℝ → ℝ, ContinuousOn h (Ioi 0) → BddBelow (h '' Ioi 0) →
          (∀ y > 0, (∫⁻ ω, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal
            (discount r (U y) s.toNNReal ω * |h (U y s.toNNReal ω)|) ∂volume ∂P) < ⊤) →
          let Rh := resolvent P U r h
          (∫ ω, (∫ s in Ioi (0 : ℝ), discount r X s.toNNReal ω * h (X s.toNNReal ω)) ∂P) =
            Rh x + N * (Rh γ - Rh β) ∧
          ∀ k : ℝ → ℝ, IntervalIntegrable k volume γ β → ∀ c > 0,
            payoff P r h k c x ζ X =
              ((Rh x + N * (Rh γ - Rh β + (∫ y in γ..β, k y) - c) : ℝ) : EReal))

open Classical in
/-- **Optimality of beta–gamma impulse harvesting strategies.** Assume the following data.

* The probability space is filtered, complete and right-continuous.
* `W` is a standard Brownian motion adapted to, and with increments independent of the past of,
  this filtration.
* The drift and volatility are locally Lipschitz on the closed half-line.
* Volatility is strictly positive in the interior.
* Every uncontrolled solution stays positive and finite; infinity is natural.
* The discount is bounded, continuous and bounded away from zero on the closed half-line.
* The fundamental solution `ψ` is positive, is `C²` with positive derivative in the interior,
  solves the discounted homogeneous equation, and diverges at infinity.
* `h` is continuous on positive stocks and bounded below.
* `h/r` has a finite right limit at zero.
* `k` is absolutely continuous on interior compact intervals and integrable near zero.
* Its primitive `K` is bounded below.
* Both `h` and `ℒK` have finite expected absolute discounted integrals from every positive start.
* `K/ψ` has finite nonnegative limit `Kinf` at infinity.
* `Θ` is the continuous representative of `h + ℒK` on positive stocks.
* `Θ/r` increases strictly to an interior point and decreases strictly thereafter.

Here `R` and `Rh` denote the uncontrolled resolvents of `Θ` and `h`.

For positive fee `c`, when the derivative ratio has a finite turning point, the interior
critical fee is positive. Below it the unique fitted band's reset falls and its trigger rises
strictly with the fee. From every `x > 0` its rule attains the supremum of the discounted
payoff over *all* admissible impulse controls, equal to `K(x) + Dβ(min(x,β))`.
At and above the interior critical fee `cs` and strictly below `co`, the boundary trigger is
unique, the same formula gives the value, but no admissible strategy attains it. The interval
`[cs,co)` is nonempty exactly when the turning point is finite and the right limit of the
derivative ratio at zero is negative (equivalently, the upper crossing point is finite).
In this regime `co` is the limit, as `β` tends to infinity, of the boundary fee
`Dβ(0+) − Dβ(β)`; it is infinite exactly when `Θ/r` tends to minus infinity at infinity.
Thus `c = cs` is a boundary-reset case; a finite `c = co` is not. Every sequence of positive
resets below the boundary trigger tending to zero gives payoffs converging to the value.
Otherwise the value is `Rh(x) + Kinf ψ(x)`: zero harvest attains it for `Kinf = 0`; for
`Kinf > 0` nobody attains it, and bands with any fixed positive reset and triggers tending
to infinity approach it. The zero endpoint itself is never an admissible reset.

Sources: Zhesheng Liu and Mihail Zervos, *The solution to an impulse control problem motivated
by optimal harvesting*, J. Math. Anal. Appl. 542 (2025), 128809,
https://doi.org/10.1016/j.jmaa.2024.128809; arXiv:2403.17875v2, Lemmas 4, 6–9, Theorem 10,
(40), (70), (81)–(82), (87)–(90), (92). -/
public theorem_wanted optimality_of_beta_gamma_impulse_harvesting {Ω : Type*}
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (U : ℝ → ℝ≥0 → Ω → ℝ) (b σ r h k ψ Θ : ℝ → ℝ) (Kinf : ℝ)
    (hd : HarvestData P F W U b σ r h k ψ Θ Kinf) :
    let K (x : ℝ) := ∫ u in (0 : ℝ)..x, k u
    let R := resolvent P U r Θ
    let Rh := resolvent P U r h
    let cs := criticalCost R ψ
    let finiteTurn := ∃ z > 0, 0 < deriv (slope R ψ) z
    let finiteCrossing := ∃ l : ℝ, l < 0 ∧ Tendsto (slope R ψ) (𝓝[>] 0) (𝓝 l)
    let boundaryFee (β : ℝ) := ENNReal.ofReal
      (limUnder (𝓝[>] (0 : ℝ)) (surplus R ψ β) - surplus R ψ β β)
    let co := if finiteTurn ∧ finiteCrossing then limsup boundaryFee atTop else cs
    let A := Admissible P F W b σ r
    let J := payoff P r h k
    let values (c x : ℝ) := {v : EReal | ∃ ζ X, A x ζ X ∧ J c x ζ X = v}
    let optimalBand (c x γ β : ℝ) (v : EReal) :=
      ∃ ζ X, A x ζ X ∧ FollowsBand P x γ β ζ X ∧ J c x ζ X = v
    let approxBand (c x : ℝ) (γ β : ℕ → ℝ) (v : EReal) := ∃ j : ℕ → EReal,
      (∀ n, optimalBand c x (γ n) (β n) (j n)) ∧ Tendsto j atTop (𝓝 v)
    (0 < cs ↔ finiteTurn) ∧
    (cs < co ↔ finiteTurn ∧ finiteCrossing) ∧
    (finiteTurn ∧ finiteCrossing → Tendsto boundaryFee atTop (𝓝 co) ∧
      (co = ⊤ ↔ Tendsto (fun x ↦ Θ x / r x) atTop atBot)) ∧
    (∀ c d γ β γ' β' : ℝ, 0 < c → c < d → IsFittedBand R ψ c γ β →
      IsFittedBand R ψ d γ' β' → γ' < γ ∧ β < β') ∧
    ∀ c : ℝ, 0 < c →
      ((ENNReal.ofReal c < cs ↔ ∃! p : ℝ × ℝ, IsFittedBand R ψ c p.1 p.2) ∧
       (cs ≤ ENNReal.ofReal c → ¬ ∃ γ β, IsFittedBand R ψ c γ β) ∧
       (cs ≤ ENNReal.ofReal c ∧ ENNReal.ofReal c < co ↔ ∃! β, IsBoundaryBand R ψ c β) ∧
       (co ≤ ENNReal.ofReal c → ¬ ∃ β, IsBoundaryBand R ψ c β) ∧
       ∀ x : ℝ, 0 < x →
        (∀ γ β, IsFittedBand R ψ c γ β →
          let v : EReal := candidate K R ψ β x
          sSup (values c x) = v ∧ optimalBand c x γ β v) ∧
        (∀ β, IsBoundaryBand R ψ c β →
          let v : EReal := candidate K R ψ β x
          sSup (values c x) = v ∧ v ∉ values c x ∧
          ∀ γ : ℕ → ℝ, (∀ n, γ n ∈ Ioo 0 β) → Tendsto γ atTop (𝓝 0) →
            approxBand c x γ (fun _ ↦ β) v) ∧
        (co ≤ ENNReal.ofReal c →
          let v : EReal := Rh x + Kinf * ψ x
          sSup (values c x) = v ∧ (Kinf = 0 → A x 0 (U x) ∧ J c x 0 (U x) = v) ∧
          (0 < Kinf → v ∉ values c x ∧ ∀ γ > 0, ∀ β : ℕ → ℝ, (∀ n, γ < β n) →
            Tendsto β atTop atTop → approxBand c x (fun _ ↦ γ) β v)))

end ImpulseHarvesting
