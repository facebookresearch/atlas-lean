/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProductMeasure

/-! # First-order reproduction numbers under delayed recursive contact tracing -/

@[expose] public section

namespace WantedExt.Biology.TracingDelayWanted

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology unitInterval ENNReal

/-- Vertices are sequences of child numbers, rooted at `[]`. Coordinates supply
recovery and diagnosis marks, contact clocks, and delay and success marks for
all directed tracing edges. -/
abbrev TracingNoise := (List ℕ × (ℕ ⊕ (List ℕ × Bool))) → unitInterval

/-- Independent uniform marks for the branching process. -/
noncomputable def noiseLaw : Measure TracingNoise :=
  Measure.infinitePi (fun _ => (volume : Measure unitInterval))

/-- Inverse distribution function of a nonnegative delay law, totalized on
endpoint marks and outside the probability-law domain. -/
noncomputable def delaySample (μ : Measure ℝ) (u : unitInterval) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ (u : ℝ) ≤ (μ (Iic t)).toReal}

/-- An exponential waiting time of rate `r`. -/
noncomputable def waitingTime (r : ℝ) (u : unitInterval) : ℝ :=
  -Real.log (u : ℝ) / r

/-- A contact carries the next child's number; a tracing event delivers an
attempt whose independent success mark has already been accepted. -/
inductive EventKind where
  | contact (parent : List ℕ) (child : ℕ)
  | recovery (case : List ℕ)
  | traced (case : List ℕ)

/-- A scheduled event and its absolute time. -/
structure Event where
  time : ℝ
  kind : EventKind

/-- Infected cases remain in the record after removal. -/
structure CaseRecord where
  vertex : List ℕ
  infectious : Bool

/-- A finite prefix of the outbreak's event history. -/
structure OutbreakState where
  cases : List CaseRecord
  queue : List Event

/-- Schedule a newly infected case's first contact and natural recovery. -/
noncomputable def infectionEvents (u : TracingNoise) (β γ t : ℝ)
    (v : List ℕ) : List Event :=
  [⟨t + waitingTime β (u (v, Sum.inl 2)), .contact v 0⟩,
   ⟨t + waitingTime γ (u (v, Sum.inl 0)), .recovery v⟩]

/-- Remove a case. Every diagnosis launches independent tracing attempts to
its still infectious infector and infectees, including diagnoses from tracing. -/
noncomputable def removeCase (μ : Measure ℝ) (u : TracingNoise) (p t : ℝ)
    (v : List ℕ) (diagnosed : Bool) (s : OutbreakState) : OutbreakState := by
  classical
  let neighbors := s.cases.filter fun c =>
    c.infectious && decide
      ((v ≠ [] ∧ c.vertex = v.dropLast) ∨
       (c.vertex ≠ [] ∧ c.vertex.dropLast = v))
  let attempts := if diagnosed then neighbors.filterMap (fun c =>
    if (u (v, Sum.inr (c.vertex, true)) : ℝ) < p then
      some (⟨t + delaySample μ (u (v, Sum.inr (c.vertex, false))),
        .traced c.vertex⟩ : Event)
    else none) else []
  exact ⟨s.cases.map (fun c => if c.vertex = v then {c with infectious := false} else c),
    attempts ++ s.queue⟩

/-- Process the earliest event, with ties in stable queue order. Removed cases
make no further contacts; tracing delivered after removal has no effect. -/
noncomputable def outbreakStep (μ : Measure ℝ) (u : TracingNoise)
    (β γ pObs p : ℝ) (s : OutbreakState) : OutbreakState := by
  classical
  match s.queue.mergeSort (fun e f => decide (e.time ≤ f.time)) with
  | [] => exact s
  | e :: rest =>
    let s' : OutbreakState := ⟨s.cases, rest⟩
    match e.kind with
    | .contact v k =>
      if s.cases.any (fun c => decide (c.vertex = v) && c.infectious) then
        let child := v ++ [k]
        let next : Event :=
          ⟨e.time + waitingTime β (u (v, Sum.inl (k + 3))), .contact v (k + 1)⟩
        exact ⟨⟨child, true⟩ :: s.cases,
          next :: infectionEvents u β γ e.time child ++ rest⟩
      else exact s'
    | .recovery v =>
      if s.cases.any (fun c => decide (c.vertex = v) && c.infectious) then
        exact removeCase μ u p e.time v
          (decide ((u (v, Sum.inl 1) : ℝ) < pObs)) s'
      else exact s'
    | .traced v =>
      if s.cases.any (fun c => decide (c.vertex = v) && c.infectious) then
        exact removeCase μ u p e.time v true s'
      else exact s'

/-- Event prefixes of the homogeneous linear branching outbreak with recursive
full tracing. Natural recovery has rate `γ`; direct diagnosis has probability
`pObs`. Each infectious contact infects a new case. -/
noncomputable def outbreak (μ : Measure ℝ) (u : TracingNoise)
    (β γ pObs p : ℝ) : ℕ → OutbreakState
  | 0 => ⟨[⟨[], true⟩], infectionEvents u β γ 0 []⟩
  | n + 1 => outbreakStep μ u β γ pObs p (outbreak μ u β γ pObs p n)

/-- Expected generation size, counting vertices appearing in any finite event
prefix. The root belongs to generation zero. -/
noncomputable def generationMean (μ : Measure ℝ) (β γ pObs p : ℝ) (i : ℕ) : ℝ≥0∞ := by
  classical
  exact ∫⁻ u, ∑' v : {v : List ℕ // v.length = i},
    if ∃ n, ∃ c ∈ (outbreak μ u β γ pObs p n).cases, c.vertex = v.val then 1 else 0
    ∂noiseLaw

/-- Expected offspring per case under the generation's expected counting
measure: the ratio of expected sizes of consecutive generations. -/
noncomputable def reproductionNumber (μ : Measure ℝ) (β γ pObs p : ℝ) (i : ℕ) : ℝ :=
  (generationMean μ β γ pObs p (i + 1) / generationMean μ β γ pObs p i).toReal

/-- Infectious survival without tracing. -/
noncomputable def untracedSurvival (γ a : ℝ) : ℝ := Real.exp (-γ * a)

/-- The causal convolution `((1 - κ̂) * φ)(a) = ∫_{[0, a]} (1 - κ̂ (a - t)) dμ(t)`, where
`κ̂ = untracedSurvival γ` and the delay law `μ` takes the place of the delay density `φ`, so that
point masses are included. -/
noncomputable def forwardKernel (μ : Measure ℝ) (γ a : ℝ) : ℝ :=
  ∫ t in Icc 0 a, 1 - untracedSurvival γ (a - t) ∂μ

/-- The causal convolution `(1 * φ * (1 - κ̂))(a) = ∫_{[0, a]} forwardKernel μ γ b db`, where
`κ̂ = untracedSurvival γ` and the delay law `μ` takes the place of the delay density `φ`. -/
noncomputable def backwardKernel (μ : Measure ℝ) (γ a : ℝ) : ℝ :=
  ∫ b in Icc 0 a, forwardKernel μ γ b

/-- The backward-tracing contribution before the factor `p * pObs`. -/
noncomputable def backwardContribution (μ : Measure ℝ) (β γ : ℝ) : ℝ :=
  ∫ a in Ioi 0, β ^ 2 * untracedSurvival γ a * backwardKernel μ γ a

/-- The forward-tracing contribution before the factor `p * pObs`. -/
noncomputable def forwardContribution (μ : Measure ℝ) (β γ : ℝ) : ℝ :=
  ∫ a in Ioi 0, β * untracedSurvival γ a * forwardKernel μ γ a

/-- First-order decrease coefficient for attenuation `d` and reproduction
number `R₀`. -/
noncomputable def reductionCoefficient (pObs R₀ d : ℝ) : ℝ :=
  (1 / 2) * pObs * d * R₀ * (R₀ + 1)

/-- Müller–Koopmann: every generation `i ≥ 1` has the same first-order full-tracing
correction, comprising backward and forward tracing. Fixed delay `T` attenuates
it by `exp (-γ*T)`; exponential delay of mean `T` attenuates it by `1/(1+γ*T)`.
The dimensionless delay is the mean delay divided by the mean infectious period.
Exponential delay has the larger attenuation factor for positive `γ*T`, hence a
strictly larger reduction coefficient when direct diagnosis has positive
probability. This comparison concerns first-order coefficients.

The event model implements independent exponential contact and recovery clocks,
independent diagnosis, delay and success marks, and bidirectional recursive tracing
in a homogeneous, randomly mixing early outbreak. Rates and probabilities are in
their nondegenerate domains: positive contact and total recovery rates,
nonnegative recovery components, and `pObs ∈ [0,1]`. The positive contact rate
makes normalization by expected generation size nondegenerate. The delay is a
probability measure supported on nonnegative times with vanishing mass on
`[0,ε]` as `ε → 0+`. Both specializations require `T > 0`; a zero Dirac delay
fails this short-delay-mass hypothesis. Remainders are `O(p²)` as `p → 0+`,
separately for each generation. The final limits express exponential versus
reciprocal-linear attenuation as the dimensionless delay increases.

Source: Johannes Müller and Bendix Koopmann, "The effect of delay on contact tracing",
Section 2, Proposition 2.8 and Remark 2.9, Propositions 2.10–2.11 (2016),
https://doi.org/10.48550/arXiv.1610.07054;
Mathematical Biosciences 282 (2016), 204–214,
https://doi.org/10.1016/j.mbs.2016.10.010. -/
public theorem_wanted reproductionNumber_firstOrder_delay
    (α sigma β pObs : ℝ) (hα : 0 ≤ α) (hsigma : 0 ≤ sigma)
    (hγ : 0 < α + sigma) (hβ : 0 < β) (hpObs : pObs ∈ Icc 0 1)
    (hObserved : sigma = pObs * (α + sigma))
    (hUnobserved : α = (1 - pObs) * (α + sigma)) :
    (∀ (μ : Measure ℝ), IsProbabilityMeasure μ → μ (Iio 0) = 0 →
      Tendsto (fun ε : ℝ => μ (Icc 0 ε)) (𝓝[>] 0) (𝓝 0) →
      ∀ (i : ℕ), 1 ≤ i →
        reproductionNumber μ β (α + sigma) pObs 0 i = β / (α + sigma) ∧
        Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
          (fun p => reproductionNumber μ β (α + sigma) pObs p i -
            (β / (α + sigma) - p * pObs *
              (backwardContribution μ β (α + sigma) + forwardContribution μ β (α + sigma))))
          (fun p => p ^ 2)) ∧
    (∀ (T : ℝ), 0 < T → ∀ (i : ℕ), 1 ≤ i →
      Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
        (fun p => reproductionNumber (Measure.dirac T) β (α + sigma) pObs p i -
          (β / (α + sigma) - p * reductionCoefficient pObs (β / (α + sigma))
            (Real.exp (-(α + sigma) * T))))
        (fun p => p ^ 2)) ∧
    (∀ (T : ℝ), 0 < T → ∀ (i : ℕ), 1 ≤ i →
      Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
        (fun p => reproductionNumber (expMeasure (1 / T)) β (α + sigma) pObs p i -
          (β / (α + sigma) - p * reductionCoefficient pObs (β / (α + sigma))
            (1 / (1 + T * (α + sigma)))))
        (fun p => p ^ 2)) ∧
    (∀ (T : ℝ), 0 < T →
      T / (1 / (α + sigma)) = T * (α + sigma) ∧
      Real.exp (-(α + sigma) * T) < 1 / (1 + T * (α + sigma)) ∧
      (0 < pObs →
        reductionCoefficient pObs (β / (α + sigma)) (Real.exp (-(α + sigma) * T)) <
          reductionCoefficient pObs (β / (α + sigma)) (1 / (1 + T * (α + sigma))))) ∧
    Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => x * (1 / (1 + x))) atTop (𝓝 1)

end WantedExt.Biology.TracingDelayWanted
