/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Number needed to vaccinate with an added procedural risk

The numbers needed to vaccinate of the COVIDSurg Collaborative and GlobalSurg Collaborative,
*SARS-CoV-2 vaccination modelling for safe surgery to save lives: data from an international
prospective cohort study*, British Journal of Surgery 108 (2021), 1056–1063
(doi:10.1093/bjs/znab101), Methods: the two displayed equations for the number needed to
vaccinate and `S = I × R`.

## Model

An individual faces, on each day of a year, a constant probability `D` of acquiring an infection
whose case fatality is `C`. By linearity of expectation, the expected number of fatal infections
over `n` days is `n D C`, whether or not the days are independent
(`integral_sum_indicator_inter_eq_mul`): `365 D C` over a year. The number needed to vaccinate to
prevent one infection death in a year, for a vaccine that removes the infection risk entirely, is
the reciprocal of the expected infection deaths per person-year: in the community it is
`NNV_community = 1 / (365 D C)` (`numberNeededToVaccinate.community`).

A procedure adds a window of elevated risk: `I` is the probability of acquiring the infection
within the `30` days after the procedure, and `R` the mortality attributable to such a
perioperative infection, the excess probability of death that the infection adds to the
procedure's baseline risk. The procedure-attributable mortality is `S = I R`
(`numberNeededToVaccinate.procedureMortality`). When `R` is the crude (unadjusted) difference in
mortality between infected and uninfected patients, the law of total probability makes `S`
exactly the excess of the probability of death within the window over that of a patient who is
not infected (`procedureMortality_eq_measureReal_sub`). The source's `R` is a confounder-adjusted
estimate of that difference, which equals the crude difference only without confounding. Over
the remaining `365 - 30 = 335` days the individual carries the community risk, so the expected
infection deaths per person-year are `S + 335 D C`, and the number needed to vaccinate is
`NNV_surgical = 1 / (S + 335 D C)` (`numberNeededToVaccinate`).

The definitions are read for all real `D`, `C`, `I` and `R`, with `x / 0 = 0` when a denominator
vanishes.

## Main results

* `integral_sum_indicator_inter_eq_mul`: the expected number of fatal infections over `n` days is
  `n D C`.
* `procedureMortality_eq_measureReal_sub`: when `R` is the crude difference in mortality between
  infected and uninfected patients, `S = I R` is the excess of the probability of death over that
  of an uninfected patient, and `NNV_surgical` is the reciprocal of that excess plus `335 D C`.
* `numberNeededToVaccinate_le_one_div`: if `S ≥ 0` and `D, C > 0`, then
  `NNV_surgical ≤ 1 / (335 D C)`.
* `community_div_numberNeededToVaccinate`: the ratio of the two numbers is
  `NNV_community / NNV_surgical = (S + 335 D C) / (365 D C)`.
* `numberNeededToVaccinate_lt_community_iff`: if `S ≥ 0` and `D, C > 0`, then
  `NNV_surgical < NNV_community` exactly when `S > 30 D C`, the community mortality of the `30`
  days of ordinary exposure that the perioperative window replaces.
* `strictAntiOn_community_numberNeededToVaccinate`: both numbers are strictly decreasing in the
  incidence on `D > 0` when `C > 0`, and in the case fatality on `C > 0` when `D > 0`; for
  `NNV_surgical`, provided `S ≥ 0`. Its four parts are `strictAntiOn_community_incidence`,
  `strictAntiOn_numberNeededToVaccinate_incidence`, `strictAntiOn_community_caseFatality` and
  `strictAntiOn_numberNeededToVaccinate_caseFatality`.
* `strictAntiOn_community_div_numberNeededToVaccinate`: if `S > 0` and `C > 0`, the ratio
  `NNV_community / NNV_surgical` is strictly decreasing in the incidence on `D > 0`.

The file does not model a vaccine that is less than fully protective, nor the probability that
the individual dies of the infection within the year, which for independent days is
`1 - (1 - D C) ^ 365` rather than `365 D C`.
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.Epidemiology.NumberNeededToVaccinate

open MeasureTheory ProbabilityTheory Set

/-- **Number needed to vaccinate with an added procedural risk.** An individual faces, on each
day of a year, a constant probability `D` of acquiring an infection whose case fatality is `C`,
and undergoes a procedure after which `I` is the probability of acquiring the infection within
`30` days and `R` the mortality attributable to such a perioperative infection: the excess
probability of death that the infection adds to the procedure's baseline risk. With the
procedure-attributable mortality `S = I R` (`numberNeededToVaccinate.procedureMortality`), the
number needed to vaccinate to prevent one infection death in a year, for a vaccine that removes
the infection risk entirely, is

`NNV_surgical = 1 / (S + 335 D C)`,

the reciprocal of the expected infection deaths per person-year `S + 335 D C`: `S` from the
`30`-day window, and the expected number `335 D C` of fatal infections over the remaining
`365 - 30 = 335` days of community risk (`integral_sum_indicator_inter_eq_mul`). When `R` is the
crude (unadjusted) difference in mortality between infected and uninfected patients, `S` is
exactly the excess of the probability of death within the window over that of an uninfected
patient (`procedureMortality_eq_measureReal_sub`). Without the procedure, the `365` days of
community risk give the number `NNV_community = 1 / (365 D C)`
(`numberNeededToVaccinate.community`). The formulas are read for all real `D`, `C`, `I` and `R`,
with `x / 0 = 0` when a denominator vanishes.

COVIDSurg Collaborative and GlobalSurg Collaborative, *SARS-CoV-2 vaccination modelling for safe
surgery to save lives: data from an international prospective cohort study*, Br. J. Surg. 108
(2021), 1056–1063, Methods: the two displayed equations for the number needed to vaccinate and
`S = I × R`. -/
noncomputable def numberNeededToVaccinate (D C I R : ℝ) : ℝ :=
  1 / (procedureMortality + 335 * D * C)
where
  /-- The **procedure-attributable mortality** `S = I R` of the number needed to vaccinate with
  an added procedural risk: `I` is the probability of acquiring the infection within the `30`
  days after the procedure and `R` the mortality attributable to such a perioperative infection,
  the excess probability of death that the infection adds to the procedure's baseline risk. -/
  procedureMortality : ℝ := I * R
  /-- The **community number needed to vaccinate** `NNV_community = 1 / (365 D C)`, for a daily
  probability `D` of acquiring the infection and a case fatality `C`: the reciprocal of the
  expected number `365 D C` of fatal infections over the `365` days of a year, with `x / 0 = 0`
  when `D C = 0`. -/
  community : ℝ := 1 / (365 * D * C)

open numberNeededToVaccinate (community procedureMortality)

variable {D C I R : ℝ}

/-- **Expected number of fatal infections over `n` days.** Let `μ` be a probability measure.
Suppose that on each day `i` of `n` days an individual acquires an infection, the measurable event
`infected i`, with probability `D`, and that the infection is fatal, the measurable event
`fatal i`, with conditional probability `C` given `infected i`: the case fatality (a conditional
probability given an event of probability `0` is `0`). Then the expected number of days on which
the individual acquires a fatal infection, `𝔼[∑ i, 1_{infected i ∩ fatal i}]`, is `n D C`. The
events need not be independent: this is linearity of expectation. With `n = 365` the expected
number of fatal infections over a year is `365 D C`; with `n = 335`, over the days of a year
outside a `30`-day window, it is `335 D C`.

COVIDSurg Collaborative and GlobalSurg Collaborative, Br. J. Surg. 108 (2021), 1056–1063,
Methods: the terms `D × 365 × C` and `D × 335 × C` of the two displayed equations for the number
needed to vaccinate. -/
theorem integral_sum_indicator_inter_eq_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {infected fatal : Fin n → Set Ω}
    (hinfected : ∀ i, MeasurableSet (infected i)) (hfatal : ∀ i, MeasurableSet (fatal i))
    (hD : ∀ i, μ.real (infected i) = D) (hC : ∀ i, μ[|infected i].real (fatal i) = C) :
    ∫ ω, ∑ i, (infected i ∩ fatal i).indicator (1 : Ω → ℝ) ω ∂μ = n * D * C := by
  have hmeas : ∀ i, MeasurableSet (infected i ∩ fatal i) := fun i ↦
    (hinfected i).inter (hfatal i)
  have hday : ∀ i, ∫ ω, (infected i ∩ fatal i).indicator (1 : Ω → ℝ) ω ∂μ = D * C := by
    intro i
    rw [integral_indicator_one (hmeas i), ← hD i, ← hC i, measureReal_def, measureReal_def,
      measureReal_def, ← ENNReal.toReal_mul, mul_comm, cond_mul_eq_inter (hinfected i)]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable ((infected i ∩ fatal i).indicator (1 : Ω → ℝ)) μ := fun i _ ↦
    (integrable_const (1 : ℝ)).indicator (hmeas i)
  rw [integral_finsetSum _ hint]
  simp only [hday, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **With the crude difference in mortality, the procedure-attributable mortality is an excess
probability of death.** Let `μ` be a probability measure, `infected` the measurable event of
acquiring the infection within the `30` days after the procedure, of probability `I`, and `death`
the event of dying within those days. Let `R = P(death | infected) - P(death | not infected)` be
the crude (unadjusted) difference in mortality between infected and uninfected patients. Then the
procedure-attributable mortality `S = I R` is the excess of the probability of death over that of
an uninfected patient, `S = P(death) - P(death | not infected)`, by the law of total probability.
So, for all real `D` and `C`, the number needed to vaccinate with an added procedural risk is
`NNV_surgical = 1 / (P(death) - P(death | not infected) + 335 D C)`. A conditional probability
given an event of probability `0` is `0`.

The source's `R` is a confounder-adjusted estimate of the difference in mortality between
patients with and without the infection, which equals the crude difference only without
confounding; the source notes that the crude difference is likely to overestimate the mortality
attributable to the infection.

COVIDSurg Collaborative and GlobalSurg Collaborative, Br. J. Surg. 108 (2021), 1056–1063,
Methods, “Postoperative mortality attributable to SARS-CoV-2”. -/
theorem procedureMortality_eq_measureReal_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {infected death : Set Ω} (hinfected : MeasurableSet infected)
    (hI : μ.real infected = I)
    (hR : μ[|infected].real death - μ[|infectedᶜ].real death = R) :
    procedureMortality I R = μ.real death - μ[|infectedᶜ].real death ∧
      ∀ D C : ℝ, numberNeededToVaccinate D C I R =
        1 / (μ.real death - μ[|infectedᶜ].real death + 335 * D * C) := by
  have htotal := congrArg ENNReal.toReal (cond_add_cond_compl_eq (t := death) hinfected μ)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_mul] at htotal
  simp only [← measureReal_def] at htotal
  rw [probReal_compl_eq_one_sub hinfected, hI] at htotal
  have hS : procedureMortality I R = μ.real death - μ[|infectedᶜ].real death := by
    rw [procedureMortality, ← hR, ← htotal]
    ring
  exact ⟨hS, fun D C ↦ by rw [numberNeededToVaccinate, hS]⟩

/-- **The number needed to vaccinate with a procedure is at most `1 / (335 D C)`.** If the
procedure-attributable mortality `S = I R` is nonnegative, as it is when `I, R ≥ 0`, and the
daily incidence `D` and the case fatality `C` are positive, then the number needed to vaccinate
with an added procedural risk satisfies `NNV_surgical = 1 / (S + 335 D C) ≤ 1 / (335 D C)`.

COVIDSurg Collaborative and GlobalSurg Collaborative, Br. J. Surg. 108 (2021), 1056–1063,
Methods. -/
theorem numberNeededToVaccinate_le_one_div (hS : 0 ≤ procedureMortality I R) (hD : 0 < D)
    (hC : 0 < C) : numberNeededToVaccinate D C I R ≤ 1 / (335 * D * C) := by
  rw [numberNeededToVaccinate]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- **Ratio of the community and surgical numbers needed to vaccinate.** For all real `D`, `C`,
`I` and `R`, with `x / 0 = 0`, the community number needed to vaccinate
`NNV_community = 1 / (365 D C)` and the number with an added procedural risk
`NNV_surgical = 1 / (S + 335 D C)`, where `S = I R`, have the ratio
`NNV_community / NNV_surgical = (S + 335 D C) / (365 D C)`.

COVIDSurg Collaborative and GlobalSurg Collaborative, Br. J. Surg. 108 (2021), 1056–1063,
Methods. -/
theorem community_div_numberNeededToVaccinate :
    community D C / numberNeededToVaccinate D C I R =
      (procedureMortality I R + 335 * D * C) / (365 * D * C) := by
  rw [community, numberNeededToVaccinate, one_div, one_div, inv_div_inv]

/-- **When the procedure lowers the number needed to vaccinate.** If the procedure-attributable
mortality `S = I R` is nonnegative and the daily incidence `D` and the case fatality `C` are
positive, then the number needed to vaccinate with an added procedural risk,
`NNV_surgical = 1 / (S + 335 D C)`, is smaller than the community number
`NNV_community = 1 / (365 D C)` if and only if `S > 30 D C`: the procedure-attributable mortality
exceeds the community mortality of the `30` days of ordinary exposure that the perioperative
window replaces.

COVIDSurg Collaborative and GlobalSurg Collaborative, Br. J. Surg. 108 (2021), 1056–1063,
Methods. -/
theorem numberNeededToVaccinate_lt_community_iff (hS : 0 ≤ procedureMortality I R) (hD : 0 < D)
    (hC : 0 < C) :
    numberNeededToVaccinate D C I R < community D C ↔ 30 * D * C < procedureMortality I R := by
  rw [numberNeededToVaccinate, community, one_div_lt_one_div (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith

theorem strictAntiOn_community_incidence (hC : 0 < C) :
    StrictAntiOn (fun x ↦ community x C) (Ioi 0) := by
  intro x hx y _ hxy
  have hx' : 0 < x := hx
  simp only [community]
  exact one_div_lt_one_div_of_lt (by positivity) (by gcongr)

theorem strictAntiOn_numberNeededToVaccinate_incidence (hS : 0 ≤ procedureMortality I R)
    (hC : 0 < C) : StrictAntiOn (fun x ↦ numberNeededToVaccinate x C I R) (Ioi 0) := by
  intro x hx y _ hxy
  have hx' : 0 < x := hx
  simp only [numberNeededToVaccinate]
  exact one_div_lt_one_div_of_lt (by positivity) (by gcongr)

theorem strictAntiOn_community_caseFatality (hD : 0 < D) :
    StrictAntiOn (fun x ↦ community D x) (Ioi 0) := by
  intro x hx y _ hxy
  have hx' : 0 < x := hx
  simp only [community]
  exact one_div_lt_one_div_of_lt (by positivity) (by gcongr)

theorem strictAntiOn_numberNeededToVaccinate_caseFatality (hS : 0 ≤ procedureMortality I R)
    (hD : 0 < D) : StrictAntiOn (fun x ↦ numberNeededToVaccinate D x I R) (Ioi 0) := by
  intro x hx y _ hxy
  have hx' : 0 < x := hx
  simp only [numberNeededToVaccinate]
  exact one_div_lt_one_div_of_lt (by positivity) (by gcongr)

/-- **Both numbers needed to vaccinate decrease with the incidence and the case fatality.** If the
case fatality `C` is positive, the community number needed to vaccinate
`NNV_community = 1 / (365 D C)` is a strictly decreasing function of the daily incidence `D` on
`(0, ∞)`, and so is the number with an added procedural risk `NNV_surgical = 1 / (S + 335 D C)`
when the procedure-attributable mortality `S = I R` is also nonnegative. If the incidence `D` is
positive, `NNV_community` is a strictly decreasing function of the case fatality `C` on `(0, ∞)`,
and so is `NNV_surgical` when also `S ≥ 0`. The four parts are
`strictAntiOn_community_incidence`, `strictAntiOn_numberNeededToVaccinate_incidence`,
`strictAntiOn_community_caseFatality` and `strictAntiOn_numberNeededToVaccinate_caseFatality`.

COVIDSurg Collaborative and GlobalSurg Collaborative, Br. J. Surg. 108 (2021), 1056–1063,
Methods. -/
theorem strictAntiOn_community_numberNeededToVaccinate :
    (∀ {C : ℝ}, 0 < C → StrictAntiOn (fun x ↦ community x C) (Ioi 0)) ∧
      (∀ {C I R : ℝ}, 0 ≤ procedureMortality I R → 0 < C →
        StrictAntiOn (fun x ↦ numberNeededToVaccinate x C I R) (Ioi 0)) ∧
      (∀ {D : ℝ}, 0 < D → StrictAntiOn (fun x ↦ community D x) (Ioi 0)) ∧
      (∀ {D I R : ℝ}, 0 ≤ procedureMortality I R → 0 < D →
        StrictAntiOn (fun x ↦ numberNeededToVaccinate D x I R) (Ioi 0)) :=
  ⟨strictAntiOn_community_incidence, strictAntiOn_numberNeededToVaccinate_incidence,
    strictAntiOn_community_caseFatality, strictAntiOn_numberNeededToVaccinate_caseFatality⟩

/-- **The ratio of the two numbers needed to vaccinate falls as the incidence rises.** If the
procedure-attributable mortality `S = I R` and the case fatality `C` are positive, then the ratio
`NNV_community / NNV_surgical = (S + 335 D C) / (365 D C)` of the community number needed to
vaccinate to the number with an added procedural risk is a strictly decreasing function of the
daily incidence `D` on `(0, ∞)`.

COVIDSurg Collaborative and GlobalSurg Collaborative, Br. J. Surg. 108 (2021), 1056–1063,
Methods. -/
theorem strictAntiOn_community_div_numberNeededToVaccinate (hS : 0 < procedureMortality I R)
    (hC : 0 < C) :
    StrictAntiOn (fun x ↦ community x C / numberNeededToVaccinate x C I R) (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  simp only [community_div_numberNeededToVaccinate]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (mul_pos hC hS) (sub_pos.2 hxy)]

end Domains.Biology.Epidemiology.NumberNeededToVaccinate
