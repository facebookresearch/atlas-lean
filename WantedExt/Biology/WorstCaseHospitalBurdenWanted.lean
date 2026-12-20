/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.Extr

@[expose] public section

namespace WantedExt.Biology.WorstCaseHospitalBurdenWanted

open Filter Set
open scoped Topology

noncomputable def reproductionNumber (β γI γC θ : ℝ) : ℝ :=
  β * ((1 - θ) / γI + θ / γC)

noncomputable def hospitalizationObjective (β γI γC θ : ℝ) : ℝ :=
  θ * (1 - 1 / reproductionNumber β γI γC θ)

noncomputable def endemicHospitalized (β γI γC γH ε θ : ℝ) : ℝ :=
  ε * hospitalizationObjective β γI γC θ /
    (γH + ε * (γH * reproductionNumber β γI γC θ / β + θ))

def IsEndemicEquilibrium (β γI γC γH ε θ S I C H R : ℝ) : Prop :=
  0 ≤ S ∧ 0 ≤ I ∧ 0 ≤ C ∧ 0 ≤ H ∧ 0 ≤ R ∧
    S + I + C + H + R = 1 ∧ 0 < I + C ∧
    -β * S * (I + C) + ε * R = 0 ∧
    (1 - θ) * β * S * (I + C) - γI * I = 0 ∧
    θ * β * S * (I + C) - γC * C = 0 ∧
    γC * C - γH * H = 0 ∧
    γI * I + γH * H - ε * R = 0

/-- **Worst-case severity for hospital burden in an SIRS model.** For positive transmission,
standard-course recovery, critical-course hospitalization, and hospital recovery rates, assume
`min γI γC < β`, so some severity in `[0, 1]` is epidemic. The reproduction number is
`β * ((1 - θ) / γI + θ / γC)` and the leading hospitalization objective is
`f(θ) = θ * (1 - 1 / reproductionNumber β γI γC θ)`.

For each epidemic severity, normalized nonnegative endemic equilibria exist for every `ε > 0`,
and their hospitalized component is
`Hε(θ) = ε * f(θ) / (γH + ε * (γH * reproductionNumber β γI γC θ / β + θ))`.
With all other parameters fixed, `γH * Hε(θ) / ε` tends to `f(θ)` as `ε` tends to zero from
above. At an endemic equilibrium the time-averaged cost is `k * Hε(θ)`, and its correspondingly
scaled small-waning limit is `k * f(θ)` for every `k > 0`.

The severity given below belongs to `[0, 1]`, is epidemic, and maximizes `f` and every positive
multiple of `f` over `[0, 1]`. For `γI < γC` it equals `1` when `γC ^ 2 / γI ≤ β`, and otherwise
it equals `γC / (γC - γI) * (1 - Real.sqrt (γI / β)) ∈ (0, 1)`. If `γI < β < γC`, the epidemic
threshold belongs to `(0, 1)` and this interior maximizer lies below it. For equal rates the
reproduction number is constant and the maximizer is `1`; for reversed rates it is strictly
increasing and the maximizer is `1`. The epidemic assumption specializes to `β > γI` in the
equal-rate case and `β > γC` in the reversed-rate case.

Optimization concerns the leading small-waning cost at endemic equilibrium. No exact
finite-waning maximizer or convergence of arbitrary trajectories is asserted.

Source: J. Borsotti, "An SIRS model with hospitalizations: economic impact by disease severity",
Chaos, Solitons & Fractals 200 (2025), 116951, Section 5;
https://doi.org/10.1016/j.chaos.2025.116951 (preprint arXiv:2503.03540). -/
public theorem_wanted worst_case_hospital_burden
    (β γI γC γH : ℝ) (hβ : 0 < β) (hγI : 0 < γI) (hγC : 0 < γC)
    (hγH : 0 < γH) (hepidemic : min γI γC < β) :
    let θm := if γI < γC ∧ β < γC ^ 2 / γI then
      γC / (γC - γI) * (1 - Real.sqrt (γI / β)) else 1
    let θstar := (1 / γI - 1 / β) / (1 / γI - 1 / γC)
    (γI ≤ γC → AntitoneOn (reproductionNumber β γI γC) (Icc 0 1)) ∧
    (γC < γI → StrictMonoOn (reproductionNumber β γI γC) (Icc 0 1)) ∧
    (γI = γC → ∀ θ : ℝ, reproductionNumber β γI γC θ = β / γI) ∧
    (γI < β → β < γC → θstar ∈ Ioo 0 1 ∧
      ∀ θ ∈ Icc 0 1, (1 < reproductionNumber β γI γC θ ↔ θ < θstar)) ∧
    (∀ θ ∈ Icc 0 1, 1 < reproductionNumber β γI γC θ →
      (∀ ε : ℝ, 0 < ε →
        (∃ S I C H R : ℝ, IsEndemicEquilibrium β γI γC γH ε θ S I C H R) ∧
        (∀ S I C H R : ℝ, IsEndemicEquilibrium β γI γC γH ε θ S I C H R →
          H = endemicHospitalized β γI γC γH ε θ)) ∧
      Tendsto (fun ε : ℝ => γH * endemicHospitalized β γI γC γH ε θ / ε)
        (𝓝[>] 0) (𝓝 (hospitalizationObjective β γI γC θ)) ∧
      (∀ k : ℝ, 0 < k →
        (∀ ε : ℝ, 0 < ε → ∀ t : ℝ, 0 < t →
          (∫ _ in (0 : ℝ)..t, k * endemicHospitalized β γI γC γH ε θ) / t =
            k * endemicHospitalized β γI γC γH ε θ) ∧
        Tendsto (fun ε : ℝ => γH * (k * endemicHospitalized β γI γC γH ε θ) / ε)
          (𝓝[>] 0) (𝓝 (k * hospitalizationObjective β γI γC θ)))) ∧
    θm ∈ Ioc 0 1 ∧
    1 < reproductionNumber β γI γC θm ∧
    IsMaxOn (hospitalizationObjective β γI γC) (Icc 0 1) θm ∧
    (∀ k : ℝ, 0 < k →
      IsMaxOn (fun θ => k * hospitalizationObjective β γI γC θ) (Icc 0 1) θm) ∧
    (γI < γC → γC ^ 2 / γI ≤ β → θm = 1) ∧
    (γI < γC → β < γC ^ 2 / γI →
      θm = γC / (γC - γI) * (1 - Real.sqrt (γI / β)) ∧ θm ∈ Ioo 0 1) ∧
    (γI < β → β < γC → θm ∈ Ioo 0 θstar) ∧
    (γI = γC → θm = 1) ∧
    (γC < γI → θm = 1)

end WantedExt.Biology.WorstCaseHospitalBurdenWanted
