/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.SIRDPolicyUnconfoundednessWanted
import all WantedExt.Biology.SIRDPolicyUnconfoundednessWanted
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.SIRDPolicyUnconfoundednessWanted

namespace WantedExt.Biology.CumulativeCasesParallelTrendsWanted

/-- The stochastic SIRD and overlap assumptions of policy unconfoundedness. -/
structure SIRDModel {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] where
  T : ℕ
  a : ℕ
  ha : 2 ≤ a
  haT : a ≤ T
  F : ℕ → Ω → Fin 4 → ℝ
  N : Ω → ℝ
  D : Ω → Bool
  C₁ : ℕ → Ω → ℝ
  u : ℕ → Ω → Fin 3 → ℝ
  Fpre : Ω → Fin 4 → ℝ
  β : ℝ
  lam : ℝ
  γ : ℝ
  hF : ∀ t, 1 ≤ t → t ≤ T → Measurable (F t)
  hN : Integrable N μ
  hNpos : ∀ᵐ ω ∂μ, 0 < N ω
  hD : Measurable D
  hFpre : Measurable Fpre
  hpre : Fpre =ᵐ[μ] F (a - 1)
  hcounts : ∀ t, 1 ≤ t → t ≤ T → ∀ᵐ ω ∂μ, ∀ j, 0 ≤ F t ω j
  hpopulation : ∀ t, 1 ≤ t → t ≤ T → ∀ᵐ ω ∂μ,
    N ω = F t ω 0 + F t ω 1 + F t ω 2 + F t ω 3
  hC₁ : ∀ t, a ≤ t → t ≤ T → Measurable (C₁ t)
  hC₁bounds : ∀ t, a ≤ t → t ≤ T → ∀ᵐ ω ∂μ,
    0 ≤ C₁ t ω ∧ C₁ t ω ≤ N ω
  hu : ∀ t, 2 ≤ t → t ≤ T → Measurable (u t)
  hu_integrable : ∀ t, 2 ≤ t → t ≤ T → Integrable (u t) μ
  hinfected : ∀ t, 2 ≤ t → t ≤ T → ∀ᵐ ω ∂μ,
    F t ω 1 = F (t - 1) ω 1 + β * (F (t - 1) ω 1 / N ω) * F (t - 1) ω 0 +
      u t ω 0 - (F t ω 2 - F (t - 1) ω 2) - (F t ω 3 - F (t - 1) ω 3)
  hrecovered : ∀ t, 2 ≤ t → t ≤ T → ∀ᵐ ω ∂μ,
    F t ω 2 = F (t - 1) ω 2 + lam * F (t - 1) ω 1 + u t ω 1
  hdead : ∀ t, 2 ≤ t → t ≤ T → ∀ᵐ ω ∂μ,
    F t ω 3 = F (t - 1) ω 3 + γ * F (t - 1) ω 1 + u t ω 2
  hmean_zero : ∀ t, 2 ≤ t → t ≤ T →
    μ[u t | MeasurableSpace.comap
      (fun ω => (D ω, stateHistory F (t - 1) ω)) inferInstance] =ᵐ[μ] 0
  hshock_indep : ∀ t (ht : 2 ≤ t) (htT : t ≤ T),
    CondIndepFun (MeasurableSpace.comap (F (t - 1)) inferInstance)
      (hF (t - 1) (by omega) (by omega)).comap_le
      (u t) (fun ω => (D ω, stateHistory F (t - 2) ω)) μ
  p : (Fin 4 → ℝ) → ℝ
  hp : Measurable p
  hpropensity : (fun ω => p (Fpre ω)) =ᵐ[μ]
    μ[(fun ω => if D ω then (1 : ℝ) else 0) |
      MeasurableSpace.comap Fpre inferInstance]
  ε : ℝ
  hε : 0 < ε
  htreated : ε < μ.real (D ⁻¹' {true})
  hoverlap : ∀ᵐ ω ∂μ, p (Fpre ω) < 1 - ε

/-- Untreated cumulative cases, including the pre-policy period. -/
def cumulativeCases {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : SIRDModel μ) (t : ℕ) (ω : Ω) : ℝ :=
  M.N ω - M.F t ω 0

/-- The difference between treated and untreated mean cumulative untreated-case changes. -/
noncomputable def untreatedTrendGap {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : SIRDModel μ) (t : ℕ) : ℝ :=
  (∫ ω, cumulativeCases M t ω - cumulativeCases M (M.a - 1) ω ∂μ[|M.D ⁻¹' {true}]) -
    ∫ ω, cumulativeCases M t ω - cumulativeCases M (M.a - 1) ω ∂μ[|M.D ⁻¹' {false}]

/-- Observed cumulative-case DiD minus the cumulative-case ATT; pre-policy cases are untreated. -/
noncomputable def didBias {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : SIRDModel μ) (t : ℕ) : ℝ :=
  let C₀ := cumulativeCases M
  let C : Ω → ℝ := fun ω => if M.D ω then M.C₁ t ω else C₀ t ω
  ((∫ ω, C ω - C₀ (M.a - 1) ω ∂μ[|M.D ⁻¹' {true}]) -
      (∫ ω, C ω - C₀ (M.a - 1) ω ∂μ[|M.D ⁻¹' {false}])) -
    ∫ ω, M.C₁ t ω - C₀ t ω ∂μ[|M.D ⁻¹' {true}]

/-- **Failure of parallel trends for cumulative epidemic cases.**
Under stochastic SIRD dynamics and overlap, each group's mean untreated cumulative-case change
from `a - 1` to `t` is the sum of its mean new cases, with each increment first conditioned on
the pre-policy state. Observed DiD minus ATT is the difference between these sums and equals
the untreated parallel-trends gap. It vanishes if the pre-policy state distributions agree,
or if the untreated conditional expected new cases are constant in the state in every period.
The policy-unconfoundedness prerequisite supplies the common conditional means across groups.
A finite SIRD model with overlap, unequal pre-policy state distributions, a nonzero trend gap,
and nonzero DiD bias expresses failure in general; unequal distributions need not force bias.

`SIRDModel` retains the prerequisite's measurability, integrability, bounded counts, positive
population, recurrences, shock assumptions, consistency and one-sided overlap. These ensure
finite expectations and positive group masses. The observed pre-policy outcome is `C₀ (a - 1)`,
expressing no anticipation. Constancy is almost sure under the untreated conditional law;
overlap and unconfoundedness transfer it to treated locations.

Source: B. Callaway and T. Li, "Policy evaluation during a pandemic", Journal of Econometrics
236 (2023), 105454, https://doi.org/10.1016/j.jeconom.2023.03.009, Section 4.1, Theorem 1;
Section 4.2 and Appendix A.1, Eqs. (A.1)–(A.7), for the stochastic SIRD setting. -/
public theorem_wanted cumulative_cases_parallel_trends_failure :
    (∀ {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ] (M : SIRDModel μ),
      let _identification := ❰sird_policy_unconfoundedness_and_att❱
        μ M.T M.a M.ha M.haT M.F M.N M.D M.C₁ M.u M.Fpre M.β M.lam M.γ
        M.hF M.hN M.hNpos M.hD M.hFpre M.hpre M.hcounts M.hpopulation
        M.hC₁ M.hC₁bounds M.hu M.hu_integrable M.hinfected M.hrecovered M.hdead
        M.hmean_zero M.hshock_indep M.p M.hp M.hpropensity M.ε M.hε M.htreated M.hoverlap
      let μd : Bool → Measure Ω := fun d => μ[|M.D ⁻¹' {d}]
      let C₀ := cumulativeCases M
      let inc : ℕ → Ω → ℝ := fun s ω => C₀ s ω - C₀ (s - 1) ω
      let conditional : ℕ → Bool → Ω → ℝ := fun s d =>
        (μd d)[inc s | MeasurableSpace.comap M.Fpre inferInstance]
      let nested : ℕ → Bool → ℝ := fun s d => ∫ ω, conditional s d ω ∂μd d
      ∀ t, M.a ≤ t → t ≤ M.T →
        (∀ d : Bool,
          (∫ ω, C₀ t ω - C₀ (M.a - 1) ω ∂μd d) =
            ∑ s ∈ Finset.Icc M.a t, nested s d) ∧
        didBias M t = (∑ s ∈ Finset.Icc M.a t, (nested s true - nested s false)) ∧
        didBias M t = untreatedTrendGap M t ∧
        ((Measure.map M.Fpre (μd true) = Measure.map M.Fpre (μd false) ∨
          ∃ k : ℕ → ℝ, ∀ s ∈ Finset.Icc M.a t,
            conditional s false =ᵐ[μd false] (fun _ => k s)) → didBias M t = 0)) ∧
    (∃ (ν : Measure (Fin 4)) (hν : IsProbabilityMeasure ν),
      letI := hν
      ∃ M : SIRDModel ν,
      Measure.map M.Fpre (ν[|M.D ⁻¹' {true}]) ≠
          Measure.map M.Fpre (ν[|M.D ⁻¹' {false}]) ∧
        untreatedTrendGap M M.a ≠ 0 ∧ didBias M M.a ≠ 0)

end WantedExt.Biology.CumulativeCasesParallelTrendsWanted
