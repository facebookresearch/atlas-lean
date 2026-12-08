/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.ItoIntegral
public import MathlibExt.Probability.Process.PoissonProcess
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace WantedExt.Economics.JobMatchingEconomyWanted

/-- Primitives, stochastic observations, and candidate equilibrium values for one match. -/
structure JobMatchingData (Ω : Type*) [MeasurableSpace Ω] where
  r : ℝ
  μL : ℝ
  μH : ℝ
  p₀ : ℝ
  σ : ℝ
  δ : ℝ
  b : ℝ
  meetingRate : ℝ
  κ : ℝ
  η : ℝ
  β : ℝ
  a : ℝ
  v : ℝ
  θ : ℝ
  q : ℝ
  U : ℝ
  cutoff : ℝ
  μ : Ω → ℝ
  Z : ℝ≥0 → Ω → ℝ
  X : ℝ≥0 → Ω → ℝ
  innovation : ℝ≥0 → Ω → ℝ
  belief : ℝ≥0 → Ω → ℝ
  observations : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)
  destruction : ℝ≥0 → Ω → ℕ
  separation : Ω → ℝ≥0∞
  W : ℝ → ℝ
  J : ℝ → ℝ
  wage : ℝ → ℝ

/-- The output conditional on a belief about high quality. -/
def expectedOutput (μL μH p : ℝ) : ℝ := p * μH + (1 - p) * μL

/-- The signal-to-noise ratio of the two possible match qualities. -/
noncomputable def signalToNoise (μL μH σ : ℝ) : ℝ := (μH - μL) / σ

/-- Half the instantaneous variance of posterior beliefs. -/
noncomputable def beliefHalfVariance (μL μH σ p : ℝ) : ℝ :=
  (signalToNoise μL μH σ) ^ 2 * p ^ 2 * (1 - p) ^ 2 / 2

/-- Cobb–Douglas meetings between searching workers and vacancies. -/
noncomputable def meetings (η a v : ℝ) : ℝ :=
  Real.rpow a η * Real.rpow v (1 - η)

/-- The defining conditions of the economy, including its filtering and equilibrium equations. -/
structure JobMatchingConditions (Ω : Type*) [MeasurableSpace Ω]
    (P : Measure Ω) (d : JobMatchingData Ω) : Prop where
  discount_pos : 0 < d.r
  quality_order : d.μL < d.μH
  prior_interior : d.p₀ ∈ Ioo 0 1
  noise_pos : 0 < d.σ
  destruction_pos : 0 < d.δ
  meeting_pos : 0 < d.meetingRate
  vacancy_cost_pos : 0 < d.κ
  income_bounds : d.b ∈ Icc d.μL (expectedOutput d.μL d.μH d.p₀)
  matching_elasticity : d.η ∈ Ioo 0 1
  bargaining_weight : d.β ∈ Ioo 0 1
  worker_mass : d.a ∈ Ioc 0 1
  vacancy_mass : 0 < d.v
  quality_measurable : Measurable d.μ
  binary_quality : ∀ᵐ ω ∂P, d.μ ω = d.μL ∨ d.μ ω = d.μH
  quality_prior : P {ω | d.μ ω = d.μH} = ENNReal.ofReal d.p₀
  output_noise : IsBrownianReal d.Z P
  noise_independent : IndepFun d.μ (fun ω t => d.Z t ω) P
  output_equation : ∀ t, d.X t =ᵐ[P] fun ω => d.μ ω * (t : ℝ) + d.σ * d.Z t ω
  output_measurable : ∀ t, StronglyMeasurable (d.X t)
  observation_filtration : ∀ t, d.observations t =
    ⨆ u ≤ t, MeasurableSpace.comap (d.X u) inferInstance
  posterior : ∀ t, d.belief t =ᵐ[P]
    condExp (d.observations t) P (({ω | d.μ ω = d.μH} : Set Ω).indicator (fun _ => (1 : ℝ)))
  initial_belief : d.belief 0 =ᵐ[P] fun _ => d.p₀
  belief_bounds : ∀ᵐ ω ∂P, ∀ t, d.belief t ω ∈ Icc 0 1
  belief_continuous : ∀ᵐ ω ∂P, Continuous (fun t => d.belief t ω)
  posterior_martingale : Martingale d.belief d.observations P
  innovation_equation : ∀ t, d.innovation t =ᵐ[P] fun ω =>
    (d.X t ω - ∫ u in Ioc (0 : ℝ) t,
      expectedOutput d.μL d.μH (d.belief u.toNNReal ω)) / d.σ
  innovation_brownian : IsBrownianReal d.innovation P
  innovation_adapted : Adapted d.observations d.innovation
  innovation_increments : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => d.innovation t ω - d.innovation s ω)
      inferInstance) (d.observations s) P
  ito_approximable : ∀ t, IsItoApproximable P d.observations
    (fun u ω => signalToNoise d.μL d.μH d.σ * d.belief u ω * (1 - d.belief u ω)) t
  posterior_diffusion : ∀ t, d.belief t =ᵐ[P] fun ω => d.p₀ +
    itoIntegral P d.observations d.innovation
      (fun u ω => signalToNoise d.μL d.μH d.σ * d.belief u ω * (1 - d.belief u ω)) t ω
  poisson_destruction : IsPoissonProcess d.destruction d.δ.toNNReal P
  destruction_independent : IndepFun (fun ω t => d.destruction t ω)
    (fun ω => (d.μ ω, fun t => d.Z t ω)) P
  tightness : d.θ = d.v / d.a
  worker_meeting_rate : d.meetingRate = Real.rpow d.θ (1 - d.η)
  vacancy_filling_rate : d.q = Real.rpow d.θ (-d.η)
  meetings_per_worker : meetings d.η d.a d.v / d.a = d.meetingRate
  meetings_per_vacancy : meetings d.η d.a d.v / d.v = d.q
  free_entry : d.κ = d.q * d.J d.p₀
  threshold_bounds : 0 ≤ d.cutoff ∧ d.cutoff < d.p₀
  separation_rule : ∀ᵐ ω ∂P, d.separation ω =
    sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) ''
      {t | d.belief t ω ≤ d.cutoff ∨ 0 < d.destruction t ω})
  worker_regularity : ContDiffOn ℝ 2 d.W (Ioo d.cutoff 1)
  firm_regularity : ContDiffOn ℝ 2 d.J (Ioo d.cutoff 1)
  unemployment_value : d.r * d.U = d.b + d.meetingRate * (d.W d.p₀ - d.U)
  worker_value : ∀ p ∈ Ioc d.cutoff 1,
    d.r * d.W p = d.wage p + beliefHalfVariance d.μL d.μH d.σ p * deriv (deriv d.W) p -
      d.δ * (d.W p - d.U)
  firm_value : ∀ p ∈ Ioc d.cutoff 1,
    d.r * d.J p = expectedOutput d.μL d.μH p - d.wage p +
      beliefHalfVariance d.μL d.μH d.σ p * deriv (deriv d.J) p - d.δ * d.J p
  individual_rationality : ∀ p ∈ Ioc d.cutoff 1, 0 ≤ d.W p - d.U ∧ 0 ≤ d.J p
  nash_sharing : ∀ p ∈ Ioc d.cutoff 1,
    d.β * d.J p = (1 - d.β) * (d.W p - d.U)
  nash_bargaining : ∀ p ∈ Ioc d.cutoff 1, ∀ x y : ℝ,
    0 ≤ x → 0 ≤ y → x + y = d.W p - d.U + d.J p →
    Real.rpow x d.β * Real.rpow y (1 - d.β) ≤
      Real.rpow (d.W p - d.U) d.β * Real.rpow (d.J p) (1 - d.β)
  value_matching : d.J d.cutoff = 0
  smooth_pasting : HasDerivWithinAt d.J 0 (Ici d.cutoff) d.cutoff

/-- Define the set of job-matching economies with learning about binary match quality.
Workers have unit total mass, with `a` unemployed; firms supply freely entering vacancies.
Risk neutrality is represented by linear flow payoffs and the discounted Bellman equations.
The common posterior is the conditional probability given the output history. Its innovation
is Brownian relative to that history, and its martingale SDE uses the Itô integral. Destruction
is an independent Poisson process. Meetings are Cobb–Douglas; free entry equates vacancy cost
to the filling rate times the value of a new match. Continuous Nash renegotiation is imposed
at every continuation belief. Separation occurs at the first threshold hit or destruction;
value matching and right-sided smooth pasting hold at the threshold.

The specification makes the standard regularity explicit: continuous posterior paths,
Itô-approximability on every finite horizon, and twice continuously differentiable match
values in the interior of the continuation region. Individual rationality and maximization
of the generalized Nash product spell out the bargaining rule. On-the-job search is excluded.
This requests the defining set, without an existence or uniqueness assertion for equilibrium.

Source: G. Moscarini, "Job matching and the wage distribution", Econometrica 73(2):481–516
(2005), typeset journal article, §§2, 3.1, 3.2 and 7, equations (3.1)–(3.5), (7.2)–(7.3).
https://doi.org/10.1111/j.1468-0262.2005.00586.x -/
def_wanted jobMatchingEconomy (Ω : Type*) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    { economies : Set (JobMatchingData Ω) //
      ∀ d : JobMatchingData Ω, d ∈ economies ↔ JobMatchingConditions Ω P d }

end WantedExt.Economics.JobMatchingEconomyWanted
