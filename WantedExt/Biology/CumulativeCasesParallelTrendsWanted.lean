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
public import MathlibExt.Probability.Statistics.DifferenceInDifferences
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.SIRDPolicyUnconfoundednessWanted
open MathlibExt.Probability.Causality MathlibExt.Probability.Statistics.DifferenceInDifferences

namespace WantedExt.Biology.CumulativeCasesParallelTrendsWanted

/-- **Failure of parallel trends for cumulative epidemic cases.**
Take the setting of `sird_policy_unconfoundedness_and_att`: periods `1, …, T`, policy adoption
at `a ∈ [2, T]`, untreated states `F` following the stochastic SIRD recurrences with the shock
and overlap assumptions, treatment `D`, population `N` and treated cumulative cases `C₁`. The
untreated cumulative cases are `C₀ t = N - F t 0`, the treated group is `G = {D = true}`, and the
observed outcome is `C₀ (a - 1)` before the policy (no anticipation) and
`observed G (C₀ t) (C₁ t)` at `t`. For every `t ∈ [a, T]`:
1. in each group `d`, the mean change of `C₀` from `a - 1` to `t` is the sum over `s ∈ [a, t]`
   of the group mean of the conditional mean of the increment `C₀ s - C₀ (s - 1)` given the
   pre-policy state `Fpre`;
2. the observed difference-in-differences estimand minus the treated-group ATT is the difference
   between the two groups' sums;
3. the estimand equals the ATT if the pre-policy state has the same law in both groups, or if,
   for each `s ∈ [a, t]`, the untreated group's conditional mean increment is almost surely a
   constant.
Moreover, some model on four outcomes satisfying all these hypotheses has unequal pre-policy
state laws, a nonzero untreated trend gap `E[C₀ a - C₀ (a - 1) ∣ G] - E[C₀ a - C₀ (a - 1) ∣ Gᶜ]`
and a nonzero estimand-minus-ATT at `t = a`. Group means are conditional means given `D`.

Source: B. Callaway and T. Li, "Policy evaluation during a pandemic", Journal of Econometrics
236 (2023), 105454, https://doi.org/10.1016/j.jeconom.2023.03.009, Section 4.1, Theorem 1
(parts 1 and 2), with the remark after it that unequal pre-policy distributions are the key
reason the strategy breaks down; Section 4.2, Assumption 1 and Proposition 1, which gives the
common conditional means behind part 3; Appendix A.1, Eqs. (A.1)–(A.7), for the stochastic
SIRD setting. The source does not prove part 3 or the existence claim; Proposition 1 and
Theorem 1(i) are their basis. -/
public theorem_wanted cumulative_cases_parallel_trends_failure :
    (∀ {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (T a : ℕ) (ha : 2 ≤ a) (haT : a ≤ T)
        (F : ℕ → Ω → Fin 4 → ℝ) (N : Ω → ℝ) (D : Ω → Bool)
        (C₁ : ℕ → Ω → ℝ) (u : ℕ → Ω → Fin 3 → ℝ)
        (Fpre : Ω → Fin 4 → ℝ) (β lam γ : ℝ)
        (hF : ∀ t, 1 ≤ t → t ≤ T → Measurable (F t))
        (hN : Integrable N μ) (hNpos : ∀ᵐ ω ∂μ, 0 < N ω)
        (hD : Measurable D) (hFpre : Measurable Fpre)
        (hpre : Fpre =ᵐ[μ] F (a - 1))
        (hcounts : ∀ t, 1 ≤ t → t ≤ T → ∀ᵐ ω ∂μ, ∀ j, 0 ≤ F t ω j)
        (hpopulation : ∀ t, 1 ≤ t → t ≤ T → ∀ᵐ ω ∂μ,
          N ω = F t ω 0 + F t ω 1 + F t ω 2 + F t ω 3)
        (hC₁ : ∀ t, a ≤ t → t ≤ T → Measurable (C₁ t))
        (hC₁bounds : ∀ t, a ≤ t → t ≤ T → ∀ᵐ ω ∂μ,
          0 ≤ C₁ t ω ∧ C₁ t ω ≤ N ω)
        (hu : ∀ t, 2 ≤ t → t ≤ T → Measurable (u t))
        (hu_integrable : ∀ t, 2 ≤ t → t ≤ T → Integrable (u t) μ)
        (hinfected : ∀ t, 2 ≤ t → t ≤ T → ∀ᵐ ω ∂μ,
          F t ω 1 = F (t - 1) ω 1 + β * (F (t - 1) ω 1 / N ω) * F (t - 1) ω 0 +
            u t ω 0 - (F t ω 2 - F (t - 1) ω 2) - (F t ω 3 - F (t - 1) ω 3))
        (hrecovered : ∀ t, 2 ≤ t → t ≤ T → ∀ᵐ ω ∂μ,
          F t ω 2 = F (t - 1) ω 2 + lam * F (t - 1) ω 1 + u t ω 1)
        (hdead : ∀ t, 2 ≤ t → t ≤ T → ∀ᵐ ω ∂μ,
          F t ω 3 = F (t - 1) ω 3 + γ * F (t - 1) ω 1 + u t ω 2)
        (hmean_zero : ∀ t, 2 ≤ t → t ≤ T →
          μ[u t | MeasurableSpace.comap
            (fun ω => (D ω, stateHistory F (t - 1) ω)) inferInstance] =ᵐ[μ] 0)
        (hshock_indep : ∀ t (ht : 2 ≤ t) (htT : t ≤ T),
          CondIndepFun (MeasurableSpace.comap (F (t - 1)) inferInstance)
            (hF (t - 1) (Nat.le_sub_of_add_le (ht : 1 + 1 ≤ t))
              (Nat.le_trans (Nat.sub_le t 1) htT)).comap_le
            (u t) (fun ω => (D ω, stateHistory F (t - 2) ω)) μ)
        (p : (Fin 4 → ℝ) → ℝ) (hp : Measurable p)
        (hpropensity : (fun ω => p (Fpre ω)) =ᵐ[μ]
          μ[(fun ω => if D ω then (1 : ℝ) else 0) |
            MeasurableSpace.comap Fpre inferInstance])
        (ε : ℝ) (hε : 0 < ε) (htreated : ε < μ.real (D ⁻¹' {true}))
        (hoverlap : ∀ᵐ ω ∂μ, p (Fpre ω) < 1 - ε),
      let _identification := ❰sird_policy_unconfoundedness_and_att❱
        μ T a ha haT F N D C₁ u Fpre β lam γ
        hF hN hNpos hD hFpre hpre hcounts hpopulation
        hC₁ hC₁bounds hu hu_integrable hinfected hrecovered hdead
        hmean_zero hshock_indep p hp hpropensity ε hε htreated hoverlap
      let G : Set Ω := D ⁻¹' {true}
      let μd : Bool → Measure Ω := fun d => μ[|D ⁻¹' {d}]
      let C₀ : ℕ → Ω → ℝ := fun t ω => N ω - F t ω 0
      let inc : ℕ → Ω → ℝ := fun s ω => C₀ s ω - C₀ (s - 1) ω
      let conditional : ℕ → Bool → Ω → ℝ := fun s d =>
        (μd d)[inc s | MeasurableSpace.comap Fpre inferInstance]
      let nested : ℕ → Bool → ℝ := fun s d => ∫ ω, conditional s d ω ∂μd d
      ∀ t, a ≤ t → t ≤ T →
        (∀ d : Bool,
          (∫ ω, C₀ t ω - C₀ (a - 1) ω ∂μd d) =
            ∑ s ∈ Finset.Icc a t, nested s d) ∧
        didEstimand μ G (C₀ (a - 1)) (observed G (C₀ t) (C₁ t)) - attPost μ G (C₀ t) (C₁ t) =
          ∑ s ∈ Finset.Icc a t, (nested s true - nested s false) ∧
        ((Measure.map Fpre (μd true) = Measure.map Fpre (μd false) ∨
          ∃ k : ℕ → ℝ, ∀ s ∈ Finset.Icc a t,
            conditional s false =ᵐ[μd false] (fun _ => k s)) →
          didEstimand μ G (C₀ (a - 1)) (observed G (C₀ t) (C₁ t)) =
            attPost μ G (C₀ t) (C₁ t))) ∧
    ¬ (∀ (ν : Measure (Fin 4)) [IsProbabilityMeasure ν]
        (T a : ℕ) (ha : 2 ≤ a) (haT : a ≤ T)
        (F : ℕ → Fin 4 → Fin 4 → ℝ) (N : Fin 4 → ℝ) (D : Fin 4 → Bool)
        (C₁ : ℕ → Fin 4 → ℝ) (u : ℕ → Fin 4 → Fin 3 → ℝ)
        (Fpre : Fin 4 → Fin 4 → ℝ) (β lam γ : ℝ)
        (hF : ∀ t, 1 ≤ t → t ≤ T → Measurable (F t))
        (_hN : Integrable N ν) (_hNpos : ∀ᵐ ω ∂ν, 0 < N ω)
        (_hD : Measurable D) (_hFpre : Measurable Fpre)
        (_hpre : Fpre =ᵐ[ν] F (a - 1))
        (_hcounts : ∀ t, 1 ≤ t → t ≤ T → ∀ᵐ ω ∂ν, ∀ j, 0 ≤ F t ω j)
        (_hpopulation : ∀ t, 1 ≤ t → t ≤ T → ∀ᵐ ω ∂ν,
          N ω = F t ω 0 + F t ω 1 + F t ω 2 + F t ω 3)
        (_hC₁ : ∀ t, a ≤ t → t ≤ T → Measurable (C₁ t))
        (_hC₁bounds : ∀ t, a ≤ t → t ≤ T → ∀ᵐ ω ∂ν,
          0 ≤ C₁ t ω ∧ C₁ t ω ≤ N ω)
        (_hu : ∀ t, 2 ≤ t → t ≤ T → Measurable (u t))
        (_hu_integrable : ∀ t, 2 ≤ t → t ≤ T → Integrable (u t) ν)
        (_hinfected : ∀ t, 2 ≤ t → t ≤ T → ∀ᵐ ω ∂ν,
          F t ω 1 = F (t - 1) ω 1 + β * (F (t - 1) ω 1 / N ω) * F (t - 1) ω 0 +
            u t ω 0 - (F t ω 2 - F (t - 1) ω 2) - (F t ω 3 - F (t - 1) ω 3))
        (_hrecovered : ∀ t, 2 ≤ t → t ≤ T → ∀ᵐ ω ∂ν,
          F t ω 2 = F (t - 1) ω 2 + lam * F (t - 1) ω 1 + u t ω 1)
        (_hdead : ∀ t, 2 ≤ t → t ≤ T → ∀ᵐ ω ∂ν,
          F t ω 3 = F (t - 1) ω 3 + γ * F (t - 1) ω 1 + u t ω 2)
        (_hmean_zero : ∀ t, 2 ≤ t → t ≤ T →
          ν[u t | MeasurableSpace.comap
            (fun ω => (D ω, stateHistory F (t - 1) ω)) inferInstance] =ᵐ[ν] 0)
        (_hshock_indep : ∀ t (ht : 2 ≤ t) (htT : t ≤ T),
          CondIndepFun (MeasurableSpace.comap (F (t - 1)) inferInstance)
            (hF (t - 1) (Nat.le_sub_of_add_le (ht : 1 + 1 ≤ t))
              (Nat.le_trans (Nat.sub_le t 1) htT)).comap_le
            (u t) (fun ω => (D ω, stateHistory F (t - 2) ω)) ν)
        (p : (Fin 4 → ℝ) → ℝ) (_hp : Measurable p)
        (_hpropensity : (fun ω => p (Fpre ω)) =ᵐ[ν]
          ν[(fun ω => if D ω then (1 : ℝ) else 0) |
            MeasurableSpace.comap Fpre inferInstance])
        (ε : ℝ) (_hε : 0 < ε) (_htreated : ε < ν.real (D ⁻¹' {true}))
        (_hoverlap : ∀ᵐ ω ∂ν, p (Fpre ω) < 1 - ε),
      let G : Set (Fin 4) := D ⁻¹' {true}
      let C₀ : ℕ → Fin 4 → ℝ := fun t ω => N ω - F t ω 0
      Measure.map Fpre (ν[|D ⁻¹' {true}]) ≠ Measure.map Fpre (ν[|D ⁻¹' {false}]) →
        didEstimand ν G (C₀ (a - 1)) (C₀ a) = 0 ∨
          didEstimand ν G (C₀ (a - 1)) (observed G (C₀ a) (C₁ a)) = attPost ν G (C₀ a) (C₁ a))

end WantedExt.Biology.CumulativeCasesParallelTrendsWanted
