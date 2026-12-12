/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gamma

/-!
# Viral-load dose–response model of the individual reproduction number

A transmitter has a viral-load trajectory `V(t)` (copies/mL), produced by a within-host model; time
is split into steps of one day. In a step the transmitter's viral load gives a probability
`P_t = P[V(t)]` through a Hill dose–response function. The number of exposure contacts in a step
is gamma distributed; a contact that is physically exposed has virus passed to its airway with
probability `P_t` (contagiousness), and with probability `P_t` (infectiousness) the step produces
transmissions at all. In a step that does, the number of secondary infections is the number of
exposure contacts with airway exposure. The individual reproduction number is the sum of the
secondary infections over the first 30 days.

## Main definitions

* `doseResponse`: the Hill function `P[V] = V^α / (λ^α + V^α)`.
* `exposureContactLaw`: the law of the exposure contacts `η` in a one-day step, gamma with shape
  `θ / ρ` and scale `ρ` (mean `θ`, the mean daily exposure-contact rate).
* `stepTransmissionLaw`: the law of `Ber(P) · P · η`, the secondary infections in one step.
* `individualReproductionLaw`: the law of `R₀^ind = ∑_{d < 30} T_d`, the secondary infections over
  the first 30 days, for independent steps.

## References

* A. Goyal, D. B. Reeves, E. F. Cardozo-Ojeda, J. T. Schiffer, B. T. Mayer, *Viral load and contact
  heterogeneity predict SARS-CoV-2 transmission and super-spreading events*, eLife 10 (2021),
  e63537, <https://doi.org/10.7554/eLife.63537>: Materials and methods, "Dose-response model" and
  "Transmission model and reproduction number".
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.ViralLoadDoseResponse

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

/-- The **Hill dose–response function** `P[V] = V^α / (λ^α + V^α)` of a viral load `V ≥ 0`
(copies/mL), where `λ > 0` is the viral load that gives probability `1/2` and `α > 0` is the Hill
coefficient that sets the slope. It is used both for contagiousness (passage of virus to the
airway of an exposure contact) and for infectiousness (infection given airway exposure). -/
noncomputable def doseResponse (lam alpha V : ℝ) : ℝ :=
  V ^ alpha / (lam ^ alpha + V ^ alpha)

/-- The law of the number `η` of exposure contacts of the transmitter in a step of one day: gamma
with shape `θ / ρ` and scale `ρ` (rate `1 / ρ`), so mean `θ`, the mean daily exposure-contact
rate, and dispersion controlled by `ρ > 0`. -/
noncomputable def exposureContactLaw (theta rho : ℝ) : Measure ℝ :=
  gammaMeasure (theta / rho) (1 / rho)

/-- The law of the number `T = Ber(P) · P · η` of secondary infections in a step, for a
dose–response probability `P ∈ [0, 1]` and an exposure-contact law `η`: with probability `1 - P`
(one minus the infectiousness) there is no transmission (`T = 0`), and with probability `P` the
step produces `P η` secondary infections, the exposure contacts `η` weighted by the
contagiousness `P`, with `η` drawn from the exposure-contact law independently of the Bernoulli
draw. The same dose–response probability `P` is the infectiousness and the contagiousness. -/
noncomputable def stepTransmissionLaw (P : ℝ) (η : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - P) • Measure.dirac 0 + ENNReal.ofReal P • η.map (fun x => P * x)

/-- The number of days over which the secondary infections of an individual are summed. -/
def horizonDays : ℕ := 30

/-- The law of the **individual reproduction number** `R₀^ind = ∑_{d < 30} T_d` of a transmitter
with viral load `V d` on day `d` after infection, `d < 30`. The parameters are `λ`
(`lam`) and `α` (`alpha`) of the Hill dose–response function and the mean `θ` (`theta`) and
dispersion `ρ` (`rho`) of the exposure contacts per day. The daily secondary infections `T_d` are
independent (the draws of different days do not depend on each other), with the laws
`stepTransmissionLaw (doseResponse lam alpha (V d)) (exposureContactLaw theta rho)`, a step of one
day. -/
noncomputable def individualReproductionLaw (lam alpha theta rho : ℝ) (V : Fin horizonDays → ℝ) :
    Measure ℝ :=
  (Measure.pi fun d : Fin horizonDays =>
      stepTransmissionLaw (doseResponse lam alpha (V d)) (exposureContactLaw theta rho)).map
    fun t => ∑ d, t d

/-- The dose–response probability is nonnegative for a nonnegative viral load. -/
theorem doseResponse_nonneg {lam alpha V : ℝ} (hlam : 0 < lam) (hV : 0 ≤ V) :
    0 ≤ doseResponse lam alpha V := by
  unfold doseResponse
  have h1 : 0 ≤ V ^ alpha := rpow_nonneg hV alpha
  have h2 : 0 < lam ^ alpha := rpow_pos_of_pos hlam alpha
  positivity

/-- The dose–response probability is at most `1`. -/
theorem doseResponse_le_one {lam alpha V : ℝ} (hlam : 0 < lam) (hV : 0 ≤ V) :
    doseResponse lam alpha V ≤ 1 := by
  unfold doseResponse
  have h1 : 0 ≤ V ^ alpha := rpow_nonneg hV alpha
  have h2 : 0 < lam ^ alpha := rpow_pos_of_pos hlam alpha
  rw [div_le_one (by positivity)]
  linarith

/-- The viral load `λ` gives dose–response probability `1/2`. -/
theorem doseResponse_self {lam alpha : ℝ} (hlam : 0 < lam) :
    doseResponse lam alpha lam = 1 / 2 := by
  unfold doseResponse
  have h2 : 0 < lam ^ alpha := rpow_pos_of_pos hlam alpha
  field_simp
  ring

/-- For a probability `P ∈ [0, 1]` and an exposure-contact law that is a probability measure, the
law of the secondary infections in a step is a probability measure. -/
theorem isProbabilityMeasure_stepTransmissionLaw {P : ℝ} (hP₀ : 0 ≤ P) (hP₁ : P ≤ 1)
    (η : Measure ℝ) [IsProbabilityMeasure η] : IsProbabilityMeasure (stepTransmissionLaw P η) := by
  refine ⟨?_⟩
  have hmap : (η.map (fun x => P * x)) Set.univ = 1 := by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
    simp
  simp only [stepTransmissionLaw, add_apply, smul_apply, smul_eq_mul,
    measure_univ, hmap, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) hP₀]
  simp

/-- For a Hill function with `λ > 0`, `α > 0` and nonnegative viral loads, and a gamma
exposure-contact law with `θ, ρ > 0`, the law of the individual reproduction number is a
probability measure. -/
theorem isProbabilityMeasure_individualReproductionLaw {lam alpha theta rho : ℝ} (hlam : 0 < lam)
    (htheta : 0 < theta) (hrho : 0 < rho) {V : Fin horizonDays → ℝ} (hV : ∀ d, 0 ≤ V d) :
    IsProbabilityMeasure (individualReproductionLaw lam alpha theta rho V) := by
  have hη : IsProbabilityMeasure (exposureContactLaw theta rho) :=
    isProbabilityMeasure_gammaMeasure (div_pos htheta hrho) (one_div_pos.2 hrho)
  have hstep : ∀ d, IsProbabilityMeasure
      (stepTransmissionLaw (doseResponse lam alpha (V d)) (exposureContactLaw theta rho)) :=
    fun d => isProbabilityMeasure_stepTransmissionLaw (doseResponse_nonneg hlam (hV d))
      (doseResponse_le_one hlam (hV d)) _
  have := hstep
  unfold individualReproductionLaw
  have hmeas : AEMeasurable (fun t : Fin horizonDays → ℝ => ∑ d, t d)
      (Measure.pi fun d : Fin horizonDays =>
        stepTransmissionLaw (doseResponse lam alpha (V d)) (exposureContactLaw theta rho)) :=
    (Finset.measurable_sum _ fun d _ => measurable_pi_apply d).aemeasurable
  exact ⟨by rw [Measure.map_apply_of_aemeasurable hmeas MeasurableSet.univ]; simp⟩

end Domains.Biology.Epidemiology.ViralLoadDoseResponse
