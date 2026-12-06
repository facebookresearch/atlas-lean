/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw

/-!
# The Wells–Riley equation for airborne infection

In a well-mixed room with steady outdoor-air ventilation rate `Q`, `I` infectors each emit
infectious quanta at rate `q`, and each susceptible breathes at pulmonary ventilation rate
`p` for an exposure time `t`. At the steady-state quanta concentration `Iq/Q` each
susceptible inhales the dose `Iqpt/Q`; the inhaled quanta count is Poisson with mean equal
to the dose, and a susceptible is infected exactly when it inhales at least one quantum.
The infection probability is then `P = 1 - exp(-Iqpt/Q)`, a dose of one quantum infects
with probability `1 - e⁻¹` (the defining property of a quantum), the expected number of
new cases among `S` susceptibles is `SP`, and a target infection probability `P⋆ ∈ (0, 1)`
requires the ventilation rate `Q ≥ Iqpt/(-ln(1 - P⋆))`.

`Domains.Biology.Epidemiology.WellsRiley.wells_riley_equation` proves the same four
conclusions for a natural number of infectors and counts on `Fin S → ℕ`; the statement here
allows a real `I ≥ 0` and any probability space.

## References

* H. Dai and B. Zhao, *Association of the infection probability of COVID-19 with
  ventilation rates in confined spaces*, Building Simulation 13 (2020),
  <https://doi.org/10.1007/s12273-020-0703-5> (PMC7398856).
* E. C. Riley, G. Murphy and R. L. Riley, *Airborne spread of measles in a suburban
  elementary school*, American Journal of Epidemiology 107 (1978) 421–432,
  <https://doi.org/10.1093/oxfordjournals.aje.a112560>.
* W. F. Wells, *Airborne contagion and air hygiene*, Harvard University Press for the
  Commonwealth Fund (1955), Chapter XI: Ninth Postulate, p. 123, and *The quantum of
  contagium*, p. 124.
-/

@[expose] public section

namespace WantedExt.Biology.WellsRileyWanted

open MeasureTheory ProbabilityTheory

/-- **Inhaled dose.** The steady-state inhaled quanta dose `Iqpt/Q`: `I` infectors emitting
quanta at rate `q`, susceptibles breathing at rate `p` for time `t`, with ventilation rate `Q`.
It has its physical meaning for `I ≥ 0` and `q, p, t, Q > 0`; at `Q = 0` the quotient is read
as `0`. -/
noncomputable def inhaledDose (I q p t Q : ℝ) : ℝ := I * q * p * t / Q

/-- **Wells–Riley infection probability.** The value `1 - exp(-Iqpt/Q)` for the inhaled dose
`Iqpt/Q`. It has its probabilistic meaning for `I ≥ 0` and `q, p, t, Q > 0`. -/
noncomputable def infectionProb (I q p t Q : ℝ) : ℝ :=
  1 - Real.exp (-inhaledDose I q p t Q)

/-- **Ventilation bound.** The value `Iqpt/(-ln(1 - P⋆))` for `I` infectors emitting quanta at
rate `q`, breathing rate `p`, exposure time `t` and a target infection probability
`P⋆ ∈ (0, 1)`. That a ventilation rate at or above it is exactly what keeps the infection
probability at or below `P⋆` is stated by `wells_riley`, not here. -/
noncomputable def requiredVentilation (I q p t Pstar : ℝ) : ℝ :=
  I * q * p * t / (-Real.log (1 - Pstar))

/-- **Nonnegativity of the inhaled dose.** If `Q > 0`, `I ≥ 0` and `q, p, t > 0`, the inhaled
dose `Iqpt/Q` is nonnegative. -/
lemma inhaledDose_nonneg (I q p t Q : ℝ) (hQ : 0 < Q) (hI : 0 ≤ I) (hq : 0 < q)
    (hp : 0 < p) (ht : 0 < t) : 0 ≤ inhaledDose I q p t Q := by
  unfold inhaledDose
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hI (le_of_lt hq)) (le_of_lt hp))
    (le_of_lt ht)) (le_of_lt hQ)

/-- **Wells–Riley equation** (Dai–Zhao; Riley–Murphy–Riley; Wells). In a well-mixed room
with ventilation rate `Q > 0`, `I ≥ 0` infectors emitting quanta at rate `q > 0`, and
susceptibles breathing at rate `p > 0` for time `t > 0`, let the inhaled quanta counts
`N i` for the `S` susceptibles each be Poisson with mean the inhaled dose `Iqpt/Q`.
Then the probability that a susceptible is infected (inhales at least one
quantum) is `P = 1 - exp(-Iqpt/Q)` for every susceptible; a unit dose infects with
probability `1 - e⁻¹`, the defining property of a quantum; the expected number of new
cases among the `S` susceptibles (the expected number of `i` with `N i ≥ 1`) is
`S * P`; and a target `P⋆ ∈ (0, 1)` is met exactly when
`Q ≥ Iqpt/(-ln(1 - P⋆))`.
Sources: H. Dai, B. Zhao, Building Simulation 13 (2020),
<https://doi.org/10.1007/s12273-020-0703-5>; E. C. Riley, G. Murphy, R. L. Riley, Am. J.
Epidemiol. 107 (1978) 421–432, <https://doi.org/10.1093/oxfordjournals.aje.a112560>;
W. F. Wells, *Airborne contagion and air hygiene* (1955), Ch. XI. -/
theorem_wanted wells_riley {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : ℕ) (N : Fin S → Ω → ℕ)
    (I q p t Q : ℝ) (hQ : 0 < Q) (hI : 0 ≤ I) (hq : 0 < q) (hp : 0 < p)
    (ht : 0 < t)
    (hlaw : ∀ i, HasLaw (N i) (poissonMeasure ⟨inhaledDose I q p t Q,
      inhaledDose_nonneg I q p t Q hQ hI hq hp ht⟩) μ)
    (Pstar : ℝ) (hPstar : Pstar ∈ Set.Ioo 0 1) :
    (∀ i, μ {ω | 1 ≤ N i ω} = ENNReal.ofReal (infectionProb I q p t Q))
      ∧ (inhaledDose I q p t Q = 1 →
        infectionProb I q p t Q = 1 - Real.exp (-1))
      ∧ (∫ ω, ((Finset.univ.filter fun i => 1 ≤ N i ω).card : ℝ) ∂μ
          = (S : ℝ) * infectionProb I q p t Q)
      ∧ (infectionProb I q p t Q ≤ Pstar ↔ requiredVentilation I q p t Pstar ≤ Q)

end WantedExt.Biology.WellsRileyWanted
