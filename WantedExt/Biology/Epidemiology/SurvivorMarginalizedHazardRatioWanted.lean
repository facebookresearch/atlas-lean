/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.Identifiability
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Survivor-marginalized versus causal hazard ratios

A latent subject has a frailty `u₀`, an effect modifier `u₁`, and an independent uniform threshold
`n ∈ [0,1]`.  Its potential event time in trial arm `b` is the first positive time at which
`exp (-∫ λ)` falls below `n`, for individual hazard
`f₀(t,u₀) f₁(t,u₁,b)` and baseline arm `false`, where `f₁(t,u₁,false)=1`.

The observed hazard ratio in the randomized product trial is the ratio of the arm-specific hazards
among their own survivors.  The main wanted theorem states that it equals the survivor-marginalized
causal hazard ratio, and records the homogeneous-effect frailty and heterogeneous-effect/no-frailty
special cases together with non-identification of the population causal ratio from the full
observed trial law.

Source: R. A. J. Post, E. R. van den Heuvel and H. Putter, "The built-in selection bias of hazard
ratios formalized using structural causal models", Lifetime Data Analysis 30 (2024), 404–438,
SCM (2), Definition 1, Theorems 1–2, Condition 1, Corollaries 1–2, Lemma 1 and Section 4,
https://doi.org/10.1007/s10985-024-09617-y.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SurvivorMarginalizedHazardRatioWanted

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Interval

/-- The latent frailty and effect modifier of one subject. -/
abbrev Latent := ℝ × ℝ

/-- A latent subject together with the independent uniform threshold used to generate its event
 time. -/
abbrev Subject := Latent × ℝ

/-- Uniform probability measure on `[0,1]` (whose Lebesgue mass is one). -/
noncomputable def unitUniform : Measure ℝ :=
  volume.restrict (Icc 0 1)

/-- A nonparametric structural hazard model.  The latent law may correlate frailty and effect
modifier; only the threshold is independent, by the product construction in `populationMeasure`.
`potentialTime_isLeast` states the source's minimum construction of each potential event time.
`noInfiniteDiscontinuity` is Condition 1, for both trial arms. -/
structure Model where
  /-- Joint population law of frailty and effect modifier. -/
  latentLaw : Measure Latent
  /-- The latent law is a probability law. -/
  probability_latentLaw : IsProbabilityMeasure latentLaw
  /-- Randomized assignment law on the two trial arms. -/
  armLaw : Measure Bool
  /-- The assignment law is a probability law. -/
  probability_armLaw : IsProbabilityMeasure armLaw
  /-- Both trial arms have positive assignment probability. -/
  armLaw_pos : ∀ b, 0 < armLaw.real {b}
  /-- Baseline hazard factor. -/
  f₀ : ℝ → ℝ → ℝ
  /-- Individual hazard-ratio factor in each trial arm. -/
  f₁ : ℝ → ℝ → Bool → ℝ
  /-- Potential event time in each trial arm. -/
  potentialTime : Bool → Subject → ℝ
  /-- Baseline hazard factors are nonnegative. -/
  f₀_nonneg : ∀ t u₀, 0 ≤ f₀ t u₀
  /-- Hazard-ratio factors are nonnegative. -/
  f₁_nonneg : ∀ t u₁ b, 0 ≤ f₁ t u₁ b
  /-- The unexposed arm has individual hazard ratio one. -/
  f₁_false : ∀ t u₁, f₁ t u₁ false = 1
  /-- Each individual hazard is measurable in time. -/
  measurable_hazard : ∀ u₀ u₁ b, Measurable fun t => f₀ t u₀ * f₁ t u₁ b
  /-- Each potential event time is measurable. -/
  measurable_potentialTime : ∀ b, Measurable (potentialTime b)
  /-- Almost surely, the potential event time is the first positive time at which the survival
  threshold is crossed. -/
  potentialTime_isLeast : ∀ b, ∀ᵐ x ∂latentLaw.prod unitUniform,
    IsLeast {t : ℝ | 0 < t ∧
      Real.exp (-(∫ s in (0 : ℝ)..t, f₀ s x.1.1 * f₁ s x.1.2 b)) ≤ x.2}
      (potentialTime b x)
  /-- Population individual hazards have finite expectations. -/
  populationHazard_integrable : ∀ b t,
    Integrable (fun x => f₀ t x.1.1 * f₁ t x.1.2 b) (latentLaw.prod unitUniform)
  /-- Condition 1: near each positive time, the survivor-conditional individual hazards are
  integrable (and hence have finite expectation). -/
  noInfiniteDiscontinuity : ∀ b t, 0 < t → ∃ δ > 0, ∀ h ∈ Ioo 0 δ,
    Integrable (fun x => f₀ (t + h) x.1.1 * f₁ (t + h) x.1.2 b)
      ((latentLaw.prod unitUniform)[|{x | t ≤ potentialTime b x}])

attribute [instance] Model.probability_latentLaw Model.probability_armLaw

/-- Population law of latent variables and independent uniform threshold. -/
noncomputable def Model.populationMeasure (M : Model) : Measure Subject :=
  M.latentLaw.prod unitUniform

/-- Law of the randomized trial, with assignment independent of the latent subject. -/
noncomputable def Model.trialMeasure (M : Model) : Measure (Bool × Subject) :=
  M.armLaw.prod M.populationMeasure

/-- Individual hazard at time `t` in arm `b`. -/
noncomputable def Model.individualHazard (M : Model) (b : Bool) (t : ℝ) (x : Subject) : ℝ :=
  M.f₀ t x.1.1 * M.f₁ t x.1.2 b

/-- Observed event time under causal consistency: each subject receives the potential event time of
its randomized arm. -/
noncomputable def Model.observedTime (M : Model) (x : Bool × Subject) : ℝ :=
  M.potentialTime x.1 x.2

/-- Right-hazard quotient `P(t ≤ T < t+h | T ≥ t) / h`. -/
noncomputable def hazardQuotient {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : Ω → ℝ) (t h : ℝ) : ℝ :=
  (P[|{ω | t ≤ T ω}]).real {ω | t ≤ T ω ∧ T ω < t + h} / h

/-- Right hazard, the limit of `hazardQuotient` as `h ↓ 0`. -/
noncomputable def hazard {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : Ω → ℝ) (t : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (hazardQuotient P T t)

/-- Mean of `X` among survivors with potential event time at least `t`. -/
noncomputable def survivorMean (P : Measure Subject) (T : Subject → ℝ)
    (X : Subject → ℝ) (t : ℝ) : ℝ :=
  ∫ x, X x ∂P[|{x | t ≤ T x}]

/-- Population-averaged causal hazard ratio: expected exposed individual hazard divided by expected
unexposed individual hazard. -/
noncomputable def Model.causalHazardRatio (M : Model) (t : ℝ) : ℝ :=
  (∫ x, M.individualHazard true t x ∂M.populationMeasure) /
    ∫ x, M.individualHazard false t x ∂M.populationMeasure

/-- Survivor-marginalized causal hazard ratio, with each arm averaged over the survivors of its own
counterfactual world. -/
noncomputable def Model.survivorMarginalizedHazardRatio (M : Model) (t : ℝ) : ℝ :=
  survivorMean M.populationMeasure (M.potentialTime true) (M.individualHazard true t) t /
    survivorMean M.populationMeasure (M.potentialTime false) (M.individualHazard false t) t

/-- Observed hazard ratio in the randomized trial. -/
noncomputable def Model.observedHazardRatio (M : Model) (t : ℝ) : ℝ :=
  hazard (M.trialMeasure[|{x | x.1 = true}]) M.observedTime t /
    hazard (M.trialMeasure[|{x | x.1 = false}]) M.observedTime t

/-- Laplace transform `L(c) = E[exp(-c U)]`. -/
noncomputable def laplace (P : Measure Subject) (U : Subject → ℝ) (c : ℝ) : ℝ :=
  ∫ x, Real.exp (-c * U x) ∂P

/-- The negative logarithmic right derivative `-L'(c)/L(c)` of a Laplace transform on
`[0,∞)`. At `c=0`, `derivWithin` gives the right derivative. -/
noncomputable def laplaceTilt (L : ℝ → ℝ) (c : ℝ) : ℝ :=
  -derivWithin L (Ici 0) c / L c

/-- Cumulative hazard `Λ_b(t)=∫₀ᵗ λ₀(s) g(s,b) ds` in a homogeneous-effect multiplicative-frailty
model. -/
noncomputable def cumulativeHazard (base : ℝ → ℝ) (g : ℝ → Bool → ℝ)
    (b : Bool) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, base s * g s b

/-- Observed-data law of randomized arm and event time. -/
noncomputable def Model.observedLaw (M : Model) : Measure (Bool × ℝ) :=
  M.trialMeasure.map fun x => (x.1, M.observedTime x)

/-- **Survivor-marginalized versus causal hazard ratio.** At every positive time with survivors in
both potential worlds, the observed hazard ratio in the randomized trial equals the ratio of the
mean individual hazards among the survivors of their own worlds.

For a homogeneous individual effect `g`, this is `g(t,true)` times the ratio of survivor-mean
frailties.  Under multiplicative frailty `f₀(t,u)=u λ₀(t)`, the survivor mean is the negative
logarithmic derivative of the frailty Laplace transform at the arm's cumulative hazard; this
function is nonincreasing, and the frailty factor is at least one when exposure lowers cumulative
hazard and at most one when it raises cumulative hazard.

With no frailty and ordered heterogeneous individual effects `f₁(t,u,true)=u h(t)`, the
survivor-marginalized ratio is the survivor mean of the individual ratios and is at most their
population mean, which is the causal hazard ratio. The theorem also states that the randomized
observed law does not identify that population causal hazard ratio over the nonparametric model
class.

Source: Post, van den Heuvel and Putter (2024), Definition 1, Theorems 1–2, Corollaries 1–2,
Lemma 1 and Section 4,
https://doi.org/10.1007/s10985-024-09617-y. -/
theorem_wanted survivor_marginalized_causal_hazard_ratio (M : Model) (t : ℝ) (ht : 0 < t)
    (hsurv : ∀ b, 0 < M.populationMeasure.real {x | t ≤ M.potentialTime b x}) :
    M.observedHazardRatio t = M.survivorMarginalizedHazardRatio t ∧
    (¬ MathlibExt.Probability.Statistics.IsIdentifiedBy
      (fun M : Model => M.observedLaw) (fun M => M.causalHazardRatio t)) ∧
    (∀ g : ℝ → Bool → ℝ, (∀ s u₁ b, M.f₁ s u₁ b = g s b) →
      M.survivorMarginalizedHazardRatio t =
        g t true *
          (survivorMean M.populationMeasure (M.potentialTime true) (fun x => M.f₀ t x.1.1) t /
            survivorMean M.populationMeasure (M.potentialTime false) (fun x => M.f₀ t x.1.1) t) ∧
      ∀ base : ℝ → ℝ, (∀ s u₀, M.f₀ s u₀ = u₀ * base s) →
        (∀ᵐ x ∂M.populationMeasure, 0 < x.1.1) →
        let U : Subject → ℝ := fun x => x.1.1
        let L : ℝ → ℝ := laplace M.populationMeasure U
        let Λ : Bool → ℝ := fun b => cumulativeHazard base g b t
        Integrable U M.populationMeasure →
        (∀ b, survivorMean M.populationMeasure (M.potentialTime b) U t = laplaceTilt L (Λ b)) ∧
        AntitoneOn (laplaceTilt L) (Ici 0) ∧
        (Λ true < Λ false →
          1 ≤ survivorMean M.populationMeasure (M.potentialTime true) U t /
            survivorMean M.populationMeasure (M.potentialTime false) U t) ∧
        (Λ false < Λ true →
          survivorMean M.populationMeasure (M.potentialTime true) U t /
            survivorMean M.populationMeasure (M.potentialTime false) U t ≤ 1)) ∧
    (∀ (base h : ℝ → ℝ), (∀ s u₀, M.f₀ s u₀ = base s) → (∀ s, 0 < h s) →
      (∀ s u₁, M.f₁ s u₁ true = u₁ * h s) →
      (∀ᵐ x ∂M.populationMeasure, 0 < x.1.2) → 0 < base t →
      M.survivorMarginalizedHazardRatio t =
          survivorMean M.populationMeasure (M.potentialTime true)
            (fun x => M.f₁ t x.1.2 true) t ∧
        survivorMean M.populationMeasure (M.potentialTime true)
            (fun x => M.f₁ t x.1.2 true) t ≤
          ∫ x, M.f₁ t x.1.2 true ∂M.populationMeasure ∧
        (∫ x, M.f₁ t x.1.2 true ∂M.populationMeasure) = M.causalHazardRatio t)

end WantedExt.Biology.Epidemiology.SurvivorMarginalizedHazardRatioWanted
