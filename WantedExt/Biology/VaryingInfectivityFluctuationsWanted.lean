/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.VaryingInfectivityFluctuations
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import WantedExt.Biology.VaryingInfectivityWaningImmunityWanted

/-!
# Functional limit theorems for epidemics with varying infectivity and waning immunity

Zotsa-Ngoufack studies the reinfection model of
`Domains.Biology.Epidemiology.VaryingInfectivityFluctuations` (the model of
`WantedExt.Biology.VaryingInfectivityWaningImmunityWanted`, with bounded infectivity).
The statements below are:

* `moment_bounds` and `ae_tendsto_populationState`: the moments of the errors of the mean
  susceptibility and infectivity are `O(N^{-k/2})`, and they converge almost surely at every time;
* `proportions_tendsto_probability`: the proportions of uninfected and infected individuals converge
  in probability in `D²` to `(Ū, Ī)`;
* `fluctuationSystem_existsUnique` and `exists_fluctuation_limit`: the linear Volterra system has a
  unique continuous solution for continuous inputs, and there is a continuous centered Gaussian
  process with the covariance of one individual and the solution it drives;
* `fluctuations_tendstoInDistribution`: the fluctuations `√N (S̄^N - S̄, F̄^N - F̄)` converge in
  distribution in `D²` to that solution.

The law of large numbers (convergence in probability of `(S̄^N, F̄^N)` to `(S̄, F̄)` in `D²`) is
`WantedExt.Biology.VaryingInfectivityWaningImmunityWanted.epidemic_law_of_large_numbers`, which
covers unbounded infectivity; `x` below is any solution of its Volterra system. In `D²` the
convergence is stated on `[0, T]`, for every `T`, with the product of the J1 topologies on
`D([0, T])`; the source states it on `[0, ∞)`, for which convergence on `[0, T]` follows at the
times `T` where the limit is continuous (the limits of the fluctuations are continuous). The
infection times are driven by exponential thresholds, as in the law of large numbers, which gives
the same law as the Poisson random measures of the source. The limit of the proportions is the one
with `F̄(r)` in the exponent of the first term of `Ū` (the source prints `F̄(s)` there).

Every statement is in the model of `Model`: independent marks, profiles with `0 ≤ λ ≤ λ_*`,
`0 ≤ γ ≤ 1` and infectivity ending before susceptibility starts, and infection at the hazard
`γ F̄^N` through standard exponential thresholds. The statements on the fluctuations assume the
Assumptions 2.4–2.6 for both the initial profiles (law `μ₀`) and the later ones (law `μ`): the
source states them only for the later profiles, but its conclusion that the limit of the
fluctuations is continuous needs them for the initial profiles too (see `FluctuationAssumptions`).

## References

* A.-B. Zotsa-Ngoufack, *Functional central limit theorems for epidemic models with varying
  infectivity and waning immunity*, ESAIM: Probability and Statistics 29 (2025) 45–112,
  doi:10.1051/ps/2024015 (arXiv:2311.02260): Section 2 (Assumptions 2.4–2.6, Definition 2.7,
  Lemma 2.9, Theorems 2.2 and 2.10), Section 4 (Proposition 4.8 and Corollaries 4.9 and 4.11).
-/

@[expose] public section

namespace WantedExt.Biology.VaryingInfectivityFluctuationsWanted

open MeasureTheory ProbabilityTheory Set Filter Topology
open Domains.Biology.Epidemiology.VaryingInfectivityFluctuations
open WantedExt.Biology.VaryingInfectivityWaningImmunityWanted
open scoped ENNReal NNReal

/-- **The epidemic model of the source**: a probability space with the independent marks
`(e_{k,i}, θ_{k,i})` of the individuals (profile marks of law `μ₀` for `i = 0` and `μ` for `i > 0`,
and standard exponential thresholds), the infection counts `B` and times `τ` of the nonexplosive
reinfection epidemic with hazard `γ F̄^N`, bounded càdlàg profiles (`0 ≤ λ ≤ λ_*`,
`0 ≤ γ ≤ 1`, infectivity ending before susceptibility starts). -/
structure Model (Ω E : Type*) [MeasurableSpace Ω] [MeasurableSpace E] where
  P : Measure Ω
  μ₀ : Measure E
  μ : Measure E
  lam : E → ℝ → ℝ
  γ : E → ℝ → ℝ
  marks : ℕ → ℕ → Ω → E × ℝ
  B : (N : ℕ) → Fin N → Ω → ℝ → ℕ
  τ : (N : ℕ) → Fin N → ℕ → Ω → ℝ≥0∞
  isProbabilityMeasure_μ₀ : IsProbabilityMeasure μ₀
  isProbabilityMeasure_μ : IsProbabilityMeasure μ
  profiles₀ : HasIntegrableProfiles μ₀ lam γ
  profiles : HasIntegrableProfiles μ lam γ
  bounded : ∃ lamStar : ℝ, (∀ᵐ e ∂μ₀, ∀ t ≥ 0, lam e t ≤ lamStar) ∧
    ∀ᵐ e ∂μ, ∀ t ≥ 0, lam e t ≤ lamStar
  marks_measurable : ∀ k i, Measurable (marks k i)
  marks_indep : iIndepFun (fun p : ℕ × ℕ => marks p.1 p.2) P
  marks_law : ∀ k i, HasLaw (marks k i) ((if i = 0 then μ₀ else μ).prod (expMeasure 1)) P
  isEpidemic : IsEpidemic P lam γ marks B τ

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- **Moment bounds** (Zotsa-Ngoufack, Proposition 4.8 and Corollary 4.9). In the model of `Model`,
for `k ≥ 1`, `T ≥ 0` and a solution `x = (S̄, F̄)` of the Volterra system there is `C` with
`E |S̄^N(t) - S̄(t)|^k ≤ C N^{-k/2}` and `E |F̄^N(t) - F̄(t)|^k ≤ C N^{-k/2}` for `N ≥ k` and
`t ∈ [0, T]`.

Source: A.-B. Zotsa-Ngoufack, "Functional central limit theorems for epidemic models with varying
infectivity and waning immunity", arXiv:2311.02260, Section 4 (Proposition 4.8 and Corollary 4.9);
published in ESAIM: Probability and Statistics 29 (2025) 45–112 (doi:10.1051/ps/2024015). -/
theorem_wanted moment_bounds (M : Model Ω E) [IsProbabilityMeasure M.P] {x : ℝ → ℝ × ℝ}
    (hx : IsVolterraSolution M.μ₀ M.μ M.lam M.γ x) {k : ℕ} (hk : 0 < k) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, ∀ N : ℕ, k ≤ N → ∀ t ∈ Icc 0 T,
      (∫ ω, |(populationState M.lam M.γ M.marks M.B M.τ N ω t).1 - (x t).1| ^ k ∂M.P ≤
        C * (N : ℝ) ^ (-(k : ℝ) / 2)) ∧
      ∫ ω, |(populationState M.lam M.γ M.marks M.B M.τ N ω t).2 - (x t).2| ^ k ∂M.P ≤
        C * (N : ℝ) ^ (-(k : ℝ) / 2)

/-- **Almost sure convergence at a fixed time** (Zotsa-Ngoufack, Corollary 4.11). In the model of
`Model`, for every `t ≥ 0`, the mean susceptibility and infectivity converge almost surely to
`(S̄(t), F̄(t))` (the individuals `k = 1, …, N` being the first `N` of the same family).

Source: A.-B. Zotsa-Ngoufack, "Functional central limit theorems for epidemic models with varying
infectivity and waning immunity", arXiv:2311.02260, Section 4, Corollary 4.11; published in ESAIM:
Probability and Statistics 29 (2025) 45–112 (doi:10.1051/ps/2024015). -/
theorem_wanted ae_tendsto_populationState (M : Model Ω E) [IsProbabilityMeasure M.P]
    {x : ℝ → ℝ × ℝ} (hx : IsVolterraSolution M.μ₀ M.μ M.lam M.γ x) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂M.P, Tendsto (fun N : ℕ => populationState M.lam M.γ M.marks M.B M.τ N ω t) atTop
      (𝓝 (x t))

/-- **Law of large numbers for the proportions** (Zotsa-Ngoufack, Theorem 2.2). In the model of
`Model`, for a solution `x = (S̄, F̄)` of the Volterra system and `T > 0` at which the limits `Ū`,
`Ī` are continuous, the proportions of uninfected and infected individuals converge in probability
in `D([0, T])²` to
`(Ū, Ī)`: for every `ε > 0` the probability that the J1 distance of either component exceeds `ε`
tends to `0`.

Source: A.-B. Zotsa-Ngoufack, "Functional central limit theorems for epidemic models with varying
infectivity and waning immunity", arXiv:2311.02260, Section 2, Theorem 2.2; published in ESAIM:
Probability and Statistics 29 (2025) 45–112 (doi:10.1051/ps/2024015). -/
theorem_wanted proportions_tendsto_probability (M : Model Ω E) [IsProbabilityMeasure M.P]
    {x : ℝ → ℝ × ℝ} (hx : IsVolterraSolution M.μ₀ M.μ M.lam M.γ x) {T : ℝ} (hT : 0 < T)
    (hU : ContinuousAt (barU M.μ₀ M.μ M.lam M.γ x) T) (hI : ContinuousAt (barI M.μ₀ M.μ M.lam x) T)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ => M.P {ω | ENNReal.ofReal ε <
        max (edist (toSkorokhod T fun t => uninfectedFraction M.lam M.marks M.B M.τ N ω t)
              (toSkorokhod T (barU M.μ₀ M.μ M.lam M.γ x)))
          (edist (toSkorokhod T fun t => infectedFraction M.lam M.marks M.B M.τ N ω t)
              (toSkorokhod T (barI M.μ₀ M.μ M.lam x)))}) atTop (𝓝 0)

/-- **The fluctuation system has a unique continuous solution** (Zotsa-Ngoufack, Lemma 2.9). In the
model of `Model` with Assumptions 2.4–2.6 for the initial profiles (law `μ₀`) and the later ones
(law `μ`), for every pair of continuous paths `(J, M)` the system
`SolvesFluctuationSystem` has a continuous solution `(S, F)` on `[0, ∞)`, and any two continuous
solutions agree on `[0, ∞)`.

Source: A.-B. Zotsa-Ngoufack, "Functional central limit theorems for epidemic models with varying
infectivity and waning immunity", arXiv:2311.02260, Section 2, Lemma 2.9; published in ESAIM:
Probability and Statistics 29 (2025) 45–112 (doi:10.1051/ps/2024015). -/
theorem_wanted fluctuationSystem_existsUnique (M : Model Ω E) {x : ℝ → ℝ × ℝ}
    (hx : IsVolterraSolution M.μ₀ M.μ M.lam M.γ x)
    (hass₀ : FluctuationAssumptions M.μ₀ M.lam M.γ) (hass : FluctuationAssumptions M.μ M.lam M.γ)
    {J Mh : ℝ → ℝ} (hJ : ContinuousOn J (Ici 0)) (hM : ContinuousOn Mh (Ici 0)) :
    (∃ S F : ℝ → ℝ, ContinuousOn S (Ici 0) ∧ ContinuousOn F (Ici 0) ∧
      SolvesFluctuationSystem M.μ₀ M.μ M.lam M.γ x J Mh S F) ∧
    ∀ S F S' F' : ℝ → ℝ, ContinuousOn S (Ici 0) → ContinuousOn F (Ici 0) →
      ContinuousOn S' (Ici 0) → ContinuousOn F' (Ici 0) →
      SolvesFluctuationSystem M.μ₀ M.μ M.lam M.γ x J Mh S F →
      SolvesFluctuationSystem M.μ₀ M.μ M.lam M.γ x J Mh S' F' →
      ∀ t ≥ 0, S t = S' t ∧ F t = F' t

/-- **The Gaussian noise and the fluctuation limit** (Zotsa-Ngoufack, Definition 2.7 and
Theorem 2.10). In the model of `Model` with Assumptions 2.4–2.6 for the initial profiles (law `μ₀`)
and the later ones (law `μ`) there is a probability space with a continuous
centered Gaussian process `(Ĵ, M̂)` whose covariances are those of the susceptibility and
infectivity of one individual infected at rate `γ F̄` (`limitCov`), and continuous paths
`(Ŝ, F̂)` that solve the fluctuation system driven by `(Ĵ, M̂)` almost surely.

Source: A.-B. Zotsa-Ngoufack, "Functional central limit theorems for epidemic models with varying
infectivity and waning immunity", arXiv:2311.02260, Section 2, Definition 2.7 and Theorem 2.10;
published in ESAIM: Probability and Statistics 29 (2025) 45–112 (doi:10.1051/ps/2024015). -/
theorem_wanted exists_fluctuation_limit (M : Model Ω E) {x : ℝ → ℝ × ℝ}
    (hx : IsVolterraSolution M.μ₀ M.μ M.lam M.γ x)
    (hass₀ : FluctuationAssumptions M.μ₀ M.lam M.γ) (hass : FluctuationAssumptions M.μ M.lam M.γ) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (Jh Mh Sh Fh : ℝ → Ω' → ℝ),
      IsGaussianProcess (fun (t : ℝ≥0) ω => ((Jh t ω, Mh t ω) : ℝ × ℝ)) P' ∧
      (∀ t ≥ 0, ∫ ω, Jh t ω ∂P' = 0 ∧ ∫ ω, Mh t ω ∂P' = 0) ∧
      (∀ s ≥ 0, ∀ t ≥ 0,
        covariance (Jh s) (Jh t) P' =
          limitCov M.μ₀ M.μ M.lam M.γ (fun r => (x r).2) Prod.fst Prod.fst s t ∧
        covariance (Mh s) (Mh t) P' =
          limitCov M.μ₀ M.μ M.lam M.γ (fun r => (x r).2) Prod.snd Prod.snd s t ∧
        covariance (Mh s) (Jh t) P' =
          limitCov M.μ₀ M.μ M.lam M.γ (fun r => (x r).2) Prod.snd Prod.fst s t) ∧
      (∀ᵐ ω ∂P', ContinuousOn (fun t => Jh t ω) (Ici 0) ∧ ContinuousOn (fun t => Mh t ω) (Ici 0) ∧
        ContinuousOn (fun t => Sh t ω) (Ici 0) ∧ ContinuousOn (fun t => Fh t ω) (Ici 0)) ∧
      ∀ᵐ ω ∂P', SolvesFluctuationSystem M.μ₀ M.μ M.lam M.γ x (fun t => Jh t ω) (fun t => Mh t ω)
        (fun t => Sh t ω) (fun t => Fh t ω)

/-- **Functional central limit theorem** (Zotsa-Ngoufack, Theorem 2.10). In the model of `Model`
with Assumptions 2.4–2.6 for the initial profiles (law `μ₀`) and the later ones (law `μ`), the
fluctuations `(Ŝ^N, F̂^N) = √N (S̄^N - S̄, F̄^N - F̄)` converge in distribution in
`D([0, T])²` (with the product of the J1 topologies) to the solution `(Ŝ, F̂)` of the fluctuation
system driven by the continuous centered Gaussian process `(Ĵ, M̂)` with the covariances of
`limitCov`: for every bounded continuous `Φ` on `D([0, T])²`, `E Φ(Ŝ^N, F̂^N) → E Φ(Ŝ, F̂)`.

Source: A.-B. Zotsa-Ngoufack, "Functional central limit theorems for epidemic models with varying
infectivity and waning immunity", arXiv:2311.02260, Section 2, Theorem 2.10; published in ESAIM:
Probability and Statistics 29 (2025) 45–112 (doi:10.1051/ps/2024015). -/
theorem_wanted fluctuations_tendstoInDistribution (M : Model Ω E) [IsProbabilityMeasure M.P]
    {x : ℝ → ℝ × ℝ} (hx : IsVolterraSolution M.μ₀ M.μ M.lam M.γ x)
    (hass₀ : FluctuationAssumptions M.μ₀ M.lam M.γ) (hass : FluctuationAssumptions M.μ M.lam M.γ)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Jh Mh Sh Fh : ℝ → Ω' → ℝ}
    (hgauss : IsGaussianProcess (fun (t : ℝ≥0) ω => ((Jh t ω, Mh t ω) : ℝ × ℝ)) P')
    (hcentered : ∀ t ≥ 0, ∫ ω, Jh t ω ∂P' = 0 ∧ ∫ ω, Mh t ω ∂P' = 0)
    (hcov : ∀ s ≥ 0, ∀ t ≥ 0,
      covariance (Jh s) (Jh t) P' =
        limitCov M.μ₀ M.μ M.lam M.γ (fun r => (x r).2) Prod.fst Prod.fst s t ∧
      covariance (Mh s) (Mh t) P' =
        limitCov M.μ₀ M.μ M.lam M.γ (fun r => (x r).2) Prod.snd Prod.snd s t ∧
      covariance (Mh s) (Jh t) P' =
        limitCov M.μ₀ M.μ M.lam M.γ (fun r => (x r).2) Prod.snd Prod.fst s t)
    (hcont : ∀ᵐ ω ∂P', ContinuousOn (fun t => Jh t ω) (Ici 0) ∧
      ContinuousOn (fun t => Mh t ω) (Ici 0) ∧ ContinuousOn (fun t => Sh t ω) (Ici 0) ∧
      ContinuousOn (fun t => Fh t ω) (Ici 0))
    (hsol : ∀ᵐ ω ∂P', SolvesFluctuationSystem M.μ₀ M.μ M.lam M.γ x (fun t => Jh t ω)
      (fun t => Mh t ω) (fun t => Sh t ω) (fun t => Fh t ω))
    {T : ℝ} (hT : 0 ≤ T)
    (Φ : BoundedContinuousFunction (MathlibExt.Probability.Martingale.SkorokhodSpace T ×
      MathlibExt.Probability.Martingale.SkorokhodSpace T) ℝ) :
    Tendsto (fun N : ℕ => ∫ ω, Φ (toSkorokhod T fun t =>
        fluctuation N (populationState M.lam M.γ M.marks M.B M.τ N ω t).1 (x t).1,
      toSkorokhod T fun t =>
        fluctuation N (populationState M.lam M.γ M.marks M.B M.τ N ω t).2 (x t).2) ∂M.P) atTop
      (𝓝 (∫ ω, Φ (toSkorokhod T fun t => Sh t ω, toSkorokhod T fun t => Fh t ω) ∂P'))

end WantedExt.Biology.VaryingInfectivityFluctuationsWanted
