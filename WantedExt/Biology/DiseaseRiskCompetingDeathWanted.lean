/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.Kinship
public import WantedExt.Biology.PosteriorSurvivalHazardWanted
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Disease risk with death as a competing risk -/

@[expose] public section

namespace WantedExt.Biology.DiseaseRiskCompetingDeathWanted

open MeasureTheory Set
open WantedExt.Biology.PosteriorSurvivalHazardWanted
open scoped ENNReal BigOperators

/-- Tail probability of the first event age: being alive and disease-free.
The second coordinate of the law records disease (`true`) or death (`false`);
an infinite first event age represents no event at any finite age. -/
noncomputable def eventFreeSurvival (μ : ProbabilityMeasure (ℝ≥0∞ × Bool)) (t : ℝ) : ℝ :=
  survival ((μ : Measure (ℝ≥0∞ × Bool)).map Prod.fst) t

/-- Probability that the first event is disease and occurs by age `t`. -/
noncomputable def diseaseRisk (μ : ProbabilityMeasure (ℝ≥0∞ × Bool)) (t : ℝ) : ℝ :=
  (μ : Measure (ℝ≥0∞ × Bool)).real {z | z.1 ≤ ENNReal.ofReal t ∧ z.2 = true}

/-- Disease cumulative incidence with death as a competing first event, starting alive and
disease-free at age `τ`. The input `diseaseHazard` is the posterior disease hazard
supplied by the posterior-survival model; no unproved posterior-survival statement is assumed here.
The total hazard is `β = diseaseHazard + deathHazard`. Survival has the exponential integral
formula,
and disease incidence integrates `diseaseHazard` against this survival. On each interval
of a finite strictly increasing grid, constant disease and positive total hazards give
the interval incidence formula, its endpoint sum, and the survival recurrence.

The law `μ` records the first event and its cause, so death precludes subsequent disease.
`hstart` normalizes survival at `τ`; `htotal` uses the prerequisite's integral hazard
relation. `hdisease` identifies the finite disease sublaw with its survival-weighted
cause-specific density, explicitly connecting probabilities to hazards. Measurability and
integrability on every finite interval are the continuous-hazard regularity conditions
used in the source; they permit the stated piecewise-constant hazards. `i.castSucc` and
`i.succ` index the left and right endpoints of interval `i`; the sum at `k = 0` is empty.

Source: G. Nuel, A. Lefebvre and O. Bouaziz, "Computing individual risks based on family
history in genetic disease in the presence of competing risks", Computational and
Mathematical Methods in Medicine 2017 (2017), 9193630, Section 2.3, Lemma 3,
Equation (12), and the subsequent computation, https://doi.org/10.1155/2017/9193630. -/
public theorem_wanted disease_risk_with_competing_death
    (μ : ProbabilityMeasure (ℝ≥0∞ × Bool)) (τ : ℝ) (hτ : 0 ≤ τ)
    (diseaseHazard deathHazard : ℝ → ℝ)
    (hαmeas : Measurable diseaseHazard) (hdeathmeas : Measurable deathHazard)
    (hαnonneg : ∀ t ≥ τ, 0 ≤ diseaseHazard t)
    (hdeathnonneg : ∀ t ≥ τ, 0 ≤ deathHazard t)
    (hintegrable : ∀ t ≥ τ,
      IntervalIntegrable diseaseHazard volume τ t ∧
      IntervalIntegrable deathHazard volume τ t)
    (hstart : eventFreeSurvival μ τ = 1)
    (htotal : HasHazardFrom (eventFreeSurvival μ)
      (fun t => diseaseHazard t + deathHazard t) τ)
    (hdisease :
      ((μ : Measure (ℝ≥0∞ × Bool)).restrict {z | z.2 = true ∧ z.1 ≠ ∞}).map
          (fun z => z.1.toReal) =
        (volume.restrict (Ioi τ)).withDensity
          (fun u => ENNReal.ofReal (diseaseHazard u * eventFreeSurvival μ u)))
    (N : ℕ) (c : Fin (N + 1) → ℝ)
    (hc : StrictMono c) (hc0 : c 0 = τ)
    (α βInterval : Fin N → ℝ) (hβpos : ∀ i, 0 < βInterval i)
    (hpiece : ∀ (i : Fin N) (u : ℝ), u ∈ Ioc (c i.castSucc) (c i.succ) →
      diseaseHazard u = α i ∧ diseaseHazard u + deathHazard u = βInterval i) :
    let S := eventFreeSurvival μ
    let β := fun u => diseaseHazard u + deathHazard u
    (∀ t ≥ τ, S t = Real.exp (-(∫ u in τ..t, β u))) ∧
    (∀ t ≥ τ, diseaseRisk μ t = ∫ u in τ..t, diseaseHazard u * S u) ∧
    (∀ (i : Fin N) (t : ℝ), t ∈ Ioc (c i.castSucc) (c i.succ) →
      (∫ u in (c i.castSucc)..t, diseaseHazard u * S u) =
        α i / βInterval i * (S (c i.castSucc) - S t)) ∧
    (∀ k : Fin (N + 1), diseaseRisk μ (c k) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < k.val),
        α i / βInterval i * (S (c i.castSucc) - S (c i.succ))) ∧
    (∀ i : Fin N, S (c i.succ) =
      S (c i.castSucc) * Real.exp (-(βInterval i * (c i.succ - c i.castSucc))))

end WantedExt.Biology.DiseaseRiskCompetingDeathWanted
