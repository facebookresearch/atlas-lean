/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.ConditionalProbability
import MathlibExt.Probability.Statistics.ProbabilityRaising
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Measure.Real
import Domains.Biology.Epidemiology.SelectiveTestingInfectionBounds

/-!
# Testing and temporal monotonicity bounds on infection rates

Under selective testing with perfect specificity, testing monotonicity (the untested are no
more likely to be infected than the tested) yields the interval `[0, U₀ d]` for infection
among the untested, where `U₀ d = π d + U₁₀ d * (1 - π d)` is the upper bound for infection
among the tested, and hence population bounds `lower d ≤ P(C d) ≤ upper d`. Since infection
is cumulative, date-specific bounds refine temporally: the supremum of earlier lower bounds
and the infimum of later upper bounds still bound the infection rate, strictly narrowing the
interval exactly when an earlier lower bound is higher or a later upper bound is lower.

## Main results in `WantedExt.Biology.TestingTemporalMonotonicityWanted`

* `infectionRate_bounds_testing_temporalMonotonicity`: per-date testing-monotonicity bounds,
  monotonicity of the infection rate, and the temporal refinement with its strictness
  characterizations.

## References

* C. F. Manski and F. Molinari, "Estimating the COVID-19 infection rate: anatomy of an
  inference problem", Journal of Econometrics 220(1) (2021), 181–192, Section 2.2,
  Equations 8–13, https://doi.org/10.1016/j.jeconom.2020.04.041;
* C. F. Manski and J. V. Pepper, "Monotone instrumental variables: with an application to the
  returns to schooling", Econometrica 68(4) (2000), 997–1010, Proposition 1,
  https://doi.org/10.1111/1468-0262.00144.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.TestingTemporalMonotonicity

open MeasureTheory ProbabilityTheory Set

-- A real conditional probability times the probability of the conditioning event.
private lemma condReal_mul_apply {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {s : Set Ω}
    (hs : MeasurableSet s) (t : Set Ω) :
    μ[|s].real t * μ.real s = μ.real (s ∩ t) := by
  simpa only [measureReal_def, ENNReal.toReal_mul] using
    congrArg ENNReal.toReal (ProbabilityTheory.cond_mul_eq_inter hs t μ)

-- The law of total probability over the positives `R`, the untested `Tᶜ` and the tested
-- negatives `T ∩ Rᶜ`.
private lemma measureReal_eq_strata' {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {C T R : Set Ω}
    (hT : MeasurableSet T) (hR : MeasurableSet R) (hRT : R ⊆ T) :
    μ.real C = μ.real (C ∩ R) + μ.real (C ∩ Tᶜ) + μ.real (C ∩ (T ∩ Rᶜ)) := by
  have h₁ := measureReal_inter_add_sdiff (μ := μ) (s := C) hT
  have h₂ := measureReal_inter_add_sdiff (μ := μ) (s := C ∩ T) hR
  rw [inter_assoc, inter_eq_right.mpr hRT, sdiff_eq, inter_assoc] at h₂
  rw [sdiff_eq] at h₁
  linarith

-- The tested split into positives and tested negatives.
private lemma measureReal_tested_split {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {T R : Set Ω}
    (hR : MeasurableSet R) (hRT : R ⊆ T) :
    μ.real T = μ.real R + μ.real (T ∩ Rᶜ) := by
  have hTR : T ∩ R = R := inter_eq_right.mpr hRT
  have h := measureReal_inter_add_sdiff (μ := μ) (s := T) hR
  rw [hTR, sdiff_eq] at h
  exact h.symm

-- With zero mass of false positives, the infected positives have the mass of the positives.
private lemma measureReal_inter_of_spec {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {C R : Set Ω}
    (hC : MeasurableSet C) (hspec : μ.real (R \ C) = 0) :
    μ.real (C ∩ R) = μ.real R := by
  have h := measureReal_inter_add_sdiff (μ := μ) (s := R) hC
  rw [hspec, add_zero] at h
  rw [inter_comm]
  exact h

-- The tested infected split into positives and tested negatives.
private lemma measureReal_tested_inter {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {C T R : Set Ω}
    (hR : MeasurableSet R) (hRT : R ⊆ T) (hspec : μ.real (C ∩ R) = μ.real R) :
    μ.real (T ∩ C) = μ.real R + μ.real (C ∩ (T ∩ Rᶜ)) := by
  have hTR : T ∩ R = R := inter_eq_right.mpr hRT
  have h := measureReal_inter_add_sdiff (μ := μ) (s := T ∩ C) hR
  have e₁ : (T ∩ C) ∩ R = C ∩ R := by
    rw [inter_assoc, inter_left_comm, hTR]
  have e₂ : (T ∩ C) \ R = C ∩ (T ∩ Rᶜ) := by
    rw [sdiff_eq, inter_assoc, inter_left_comm]
  rw [e₁, e₂, hspec] at h
  exact h.symm

private theorem tested_upper_of_positiveResults_local
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {C T R : Set Ω} (hC : MeasurableSet C) (hT : MeasurableSet T)
    (hR : MeasurableSet R) (hRT : R ⊆ T) (L₁₀ U₁₀ : ℝ)
    (hspec : μ[|R].real C = 1) (h₁₀ : μ[|T ∩ Rᶜ].real C ∈ Icc L₁₀ U₁₀) :
    μ[|T].real C ≤ μ[|T].real R + U₁₀ * μ[|T].real Rᶜ := by
  have h := Domains.Biology.Epidemiology.SelectiveTestingInfectionBounds.infectionRate_bounds
    μ hC hT hR hRT (μ[|Tᶜ].real C) (μ[|Tᶜ].real C) L₁₀ U₁₀
  exact ((h.2 hspec ⟨le_rfl, le_rfl⟩ h₁₀).2.2.1).1.2

-- Per-date testing-monotonicity bounds: the positivity identity, the complement identity,
-- the two forms of the untested upper bound, the tested interval, the untested interval and
-- the population bounds.
private theorem perDate_bounds {Ω D : Type*} [MeasurableSpace Ω] [LinearOrder D]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (C T R : D → Set Ω)
    (L₁₀ U₁₀ : D → ℝ) (d : D)
    (hC : MeasurableSet (C d)) (hT : MeasurableSet (T d))
    (hR : MeasurableSet (R d)) (hRT : R d ⊆ T d)
    (hspec : μ.real (R d \ C d) = 0)
    (h₁₀ : μ[|T d ∩ (R d)ᶜ].real (C d) ∈ Icc (L₁₀ d) (U₁₀ d))
    (htesting : μ[|(T d)ᶜ].real (C d) ≤ μ[|T d].real (C d)) :
    μ.real (R d) = μ[|T d].real (R d) * μ.real (T d) ∧
    (0 < μ.real (T d) → μ[|T d].real ((R d)ᶜ) = 1 - μ[|T d].real (R d)) ∧
    (μ[|T d].real (R d) + U₁₀ d * (1 - μ[|T d].real (R d)) =
      U₁₀ d + (1 - U₁₀ d) * μ[|T d].real (R d)) ∧
    μ[|T d].real (C d) ∈ Icc (μ[|T d].real (R d) + L₁₀ d * (1 - μ[|T d].real (R d)))
      (μ[|T d].real (R d) + U₁₀ d * (1 - μ[|T d].real (R d))) ∧
    μ[|(T d)ᶜ].real (C d) ∈ Icc 0
      (μ[|T d].real (R d) + U₁₀ d * (1 - μ[|T d].real (R d))) ∧
    μ.real (C d) ∈ Icc (μ.real (R d) + L₁₀ d * (1 - μ[|T d].real (R d)) * μ.real (T d))
      (μ.real (R d) + U₁₀ d * (1 - μ[|T d].real (R d)) * μ.real (T d) +
        (μ[|T d].real (R d) + U₁₀ d * (1 - μ[|T d].real (R d))) * μ.real ((T d)ᶜ)) := by
  have hTR : T d ∩ R d = R d := inter_eq_right.mpr hRT
  have eπ : μ[|T d].real (R d) * μ.real (T d) = μ.real (R d) := by
    rw [condReal_mul_apply μ hT, hTR]
  have hRC : μ.real (C d ∩ R d) = μ.real (R d) :=
    measureReal_inter_of_spec μ hC hspec
  have eN : μ[|T d].real ((R d)ᶜ) * μ.real (T d) = μ.real (T d ∩ (R d)ᶜ) :=
    condReal_mul_apply μ hT _
  have hsplit : μ.real (T d) = μ.real (R d) + μ.real (T d ∩ (R d)ᶜ) :=
    measureReal_tested_split μ hR hRT
  have eC10 : μ[|T d ∩ (R d)ᶜ].real (C d) * μ.real (T d ∩ (R d)ᶜ) =
      μ.real (C d ∩ (T d ∩ (R d)ᶜ)) := by
    rw [condReal_mul_apply μ (hT.inter hR.compl), inter_comm (T d ∩ (R d)ᶜ) (C d)]
  have hTC : μ.real (T d ∩ C d) = μ.real (R d) + μ.real (C d ∩ (T d ∩ (R d)ᶜ)) :=
    measureReal_tested_inter μ hR hRT hRC
  have eCT : μ[|T d].real (C d) * μ.real (T d) =
      μ.real (R d) + μ.real (C d ∩ (T d ∩ (R d)ᶜ)) := by
    rw [condReal_mul_apply μ hT, hTC]
  have hstrata : μ.real (C d) = μ.real (R d) + μ.real (C d ∩ (T d)ᶜ) +
      μ.real (C d ∩ (T d ∩ (R d)ᶜ)) := by
    rw [measureReal_eq_strata' μ hT hR hRT, hRC]
  have eC0 : μ[|(T d)ᶜ].real (C d) * μ.real ((T d)ᶜ) = μ.real (C d ∩ (T d)ᶜ) := by
    rw [condReal_mul_apply μ hT.compl, inter_comm ((T d)ᶜ) (C d)]
  have hm10 : L₁₀ d * μ.real (T d ∩ (R d)ᶜ) ≤ μ.real (C d ∩ (T d ∩ (R d)ᶜ)) ∧
      μ.real (C d ∩ (T d ∩ (R d)ᶜ)) ≤ U₁₀ d * μ.real (T d ∩ (R d)ᶜ) := by
    constructor
    · calc L₁₀ d * μ.real (T d ∩ (R d)ᶜ)
          ≤ μ[|T d ∩ (R d)ᶜ].real (C d) * μ.real (T d ∩ (R d)ᶜ) :=
            mul_le_mul_of_nonneg_right h₁₀.1 measureReal_nonneg
        _ = μ.real (C d ∩ (T d ∩ (R d)ᶜ)) := eC10
    · calc μ.real (C d ∩ (T d ∩ (R d)ᶜ))
          = μ[|T d ∩ (R d)ᶜ].real (C d) * μ.real (T d ∩ (R d)ᶜ) := eC10.symm
        _ ≤ U₁₀ d * μ.real (T d ∩ (R d)ᶜ) :=
            mul_le_mul_of_nonneg_right h₁₀.2 measureReal_nonneg
  have h1mπ : (1 - μ[|T d].real (R d)) * μ.real (T d) = μ.real (T d ∩ (R d)ᶜ) := by
    linarith [hsplit, eπ]
  have hclaim2 : 0 < μ.real (T d) →
      μ[|T d].real ((R d)ᶜ) = 1 - μ[|T d].real (R d) := by
    intro hpos
    have hsum : (μ[|T d].real ((R d)ᶜ) + μ[|T d].real (R d)) * μ.real (T d) =
        1 * μ.real (T d) := by
      rw [add_mul, eN, eπ, hsplit]
      ring
    have hcancel := mul_right_cancel₀ hpos.ne' hsum
    linarith
  have hclaim3 : μ[|T d].real (R d) + U₁₀ d * (1 - μ[|T d].real (R d)) =
      U₁₀ d + (1 - U₁₀ d) * μ[|T d].real (R d) := by
    ring
  have hclaim4 : μ[|T d].real (C d) ∈ Icc
      (μ[|T d].real (R d) + L₁₀ d * (1 - μ[|T d].real (R d)))
      (μ[|T d].real (R d) + U₁₀ d * (1 - μ[|T d].real (R d))) := by
    by_cases hmT : μ.real (T d) = 0
    · have hπ0 : μ[|T d].real (R d) = 0 := by
        rw [ProbabilityRaising.condReal_apply hT, hmT, div_zero]
      have hcT0 : μ[|T d].real (C d) = 0 := by
        rw [ProbabilityRaising.condReal_apply hT, hmT, div_zero]
      have hmN0 : μ.real (T d ∩ (R d)ᶜ) = 0 := by
        have hle : μ.real (T d ∩ (R d)ᶜ) ≤ μ.real (T d) :=
          measureReal_mono (inter_subset_left (s := T d) (t := (R d)ᶜ))
        rw [hmT] at hle
        exact le_antisymm hle measureReal_nonneg
      have hc10_0 : μ[|T d ∩ (R d)ᶜ].real (C d) = 0 := by
        rw [ProbabilityRaising.condReal_apply (hT.inter hR.compl), hmN0, div_zero]
      rw [hc10_0] at h₁₀
      rw [hπ0, hcT0]
      simpa using h₁₀
    · have hpos : 0 < μ.real (T d) := measureReal_nonneg.lt_of_ne (Ne.symm hmT)
      have hsub : μ.real (T d) - μ.real (R d) = μ.real (T d ∩ (R d)ᶜ) := by
        linarith [hsplit]
      have keyL : (μ[|T d].real (R d) + L₁₀ d * (1 - μ[|T d].real (R d))) *
          μ.real (T d) = μ.real (R d) + L₁₀ d * μ.real (T d ∩ (R d)ᶜ) := by
        have e : (μ[|T d].real (R d) + L₁₀ d * (1 - μ[|T d].real (R d))) *
            μ.real (T d) = μ[|T d].real (R d) * μ.real (T d) +
              L₁₀ d * (μ.real (T d) - μ[|T d].real (R d) * μ.real (T d)) := by
          ring
        rw [e, eπ, hsub]
      have keyU : (μ[|T d].real (R d) + U₁₀ d * (1 - μ[|T d].real (R d))) *
          μ.real (T d) = μ.real (R d) + U₁₀ d * μ.real (T d ∩ (R d)ᶜ) := by
        have e : (μ[|T d].real (R d) + U₁₀ d * (1 - μ[|T d].real (R d))) *
            μ.real (T d) = μ[|T d].real (R d) * μ.real (T d) +
              U₁₀ d * (μ.real (T d) - μ[|T d].real (R d) * μ.real (T d)) := by
          ring
        rw [e, eπ, hsub]
      constructor
      · have hmul : (μ[|T d].real (R d) + L₁₀ d * (1 - μ[|T d].real (R d))) *
            μ.real (T d) ≤ μ[|T d].real (C d) * μ.real (T d) := by
          rw [keyL, eCT]
          linarith [hm10.1]
        exact le_of_mul_le_mul_right hmul hpos
      · by_cases hmR : μ.real (R d) = 0
        · have hmul : μ[|T d].real (C d) * μ.real (T d) ≤
              (μ[|T d].real (R d) + U₁₀ d * (1 - μ[|T d].real (R d))) *
                μ.real (T d) := by
            rw [keyU, eCT]
            linarith [hm10.2]
          exact le_of_mul_le_mul_right hmul hpos
        · have hpositive : μ[|R d].real (C d) = 1 := by
            rw [ProbabilityRaising.condReal_apply hR, inter_comm, hRC, div_self hmR]
          have hupper := tested_upper_of_positiveResults_local μ hC hT hR hRT
            (L₁₀ d) (U₁₀ d) hpositive h₁₀
          rw [hclaim2 hpos] at hupper
          exact hupper
  have hclaim5 : μ[|(T d)ᶜ].real (C d) ∈ Icc 0
      (μ[|T d].real (R d) + U₁₀ d * (1 - μ[|T d].real (R d))) :=
    ⟨measureReal_nonneg, htesting.trans hclaim4.2⟩
  have hmC0 : μ.real (C d ∩ (T d)ᶜ) ≤
      (μ[|T d].real (R d) + U₁₀ d * (1 - μ[|T d].real (R d))) * μ.real ((T d)ᶜ) := by
    rw [← eC0]
    exact mul_le_mul_of_nonneg_right hclaim5.2 measureReal_nonneg
  have hlower : μ.real (R d) + L₁₀ d * (1 - μ[|T d].real (R d)) * μ.real (T d) =
      μ.real (R d) + L₁₀ d * μ.real (T d ∩ (R d)ᶜ) := by
    rw [mul_assoc, h1mπ]
  have hupper : μ.real (R d) + U₁₀ d * (1 - μ[|T d].real (R d)) * μ.real (T d) +
      (μ[|T d].real (R d) + U₁₀ d * (1 - μ[|T d].real (R d))) * μ.real ((T d)ᶜ) =
      μ.real (R d) + U₁₀ d * μ.real (T d ∩ (R d)ᶜ) +
      (μ[|T d].real (R d) + U₁₀ d * (1 - μ[|T d].real (R d))) * μ.real ((T d)ᶜ) := by
    rw [mul_assoc, h1mπ]
  have hclaim6 : μ.real (C d) ∈ Icc
      (μ.real (R d) + L₁₀ d * (1 - μ[|T d].real (R d)) * μ.real (T d))
      (μ.real (R d) + U₁₀ d * (1 - μ[|T d].real (R d)) * μ.real (T d) +
        (μ[|T d].real (R d) + U₁₀ d * (1 - μ[|T d].real (R d))) * μ.real ((T d)ᶜ)) := by
    rw [hlower, hupper, hstrata]
    constructor
    · linarith [hm10.1, (measureReal_nonneg : 0 ≤ μ.real (C d ∩ (T d)ᶜ))]
    · linarith [hm10.2, hmC0]
  exact ⟨eπ.symm, hclaim2, hclaim3, hclaim4, hclaim5, hclaim6⟩

-- Temporal refinement of date-specific bounds along a monotone trajectory: the refined
-- interval, its containment, and the strictness characterizations.
private theorem temporal_bounds {D : Type*} [LinearOrder D]
    (p : D → ℝ) (hmono : Monotone p) (bLower bUpper : D → ℝ)
    (hb : ∀ d, p d ∈ Icc (bLower d) (bUpper d)) (d : D) :
    (bLower '' Iic d).Nonempty ∧ BddAbove (bLower '' Iic d) ∧
    (bUpper '' Ici d).Nonempty ∧ BddBelow (bUpper '' Ici d) ∧
    p d ∈ Icc (sSup (bLower '' Iic d)) (sInf (bUpper '' Ici d)) ∧
    bLower d ≤ sSup (bLower '' Iic d) ∧ sInf (bUpper '' Ici d) ≤ bUpper d ∧
    Icc (sSup (bLower '' Iic d)) (sInf (bUpper '' Ici d)) ⊆ Icc (bLower d) (bUpper d) ∧
    (sInf (bUpper '' Ici d) - sSup (bLower '' Iic d) < bUpper d - bLower d ↔
      (∃ d' < d, bLower d < bLower d') ∨ (∃ d' > d, bUpper d' < bUpper d)) ∧
    (Icc (sSup (bLower '' Iic d)) (sInf (bUpper '' Ici d)) ⊂ Icc (bLower d) (bUpper d) ↔
      (∃ d' < d, bLower d < bLower d') ∨ (∃ d' > d, bUpper d' < bUpper d)) ∧
    (∀ l u, IsGreatest (bLower '' Iic d) l → IsLeast (bUpper '' Ici d) u →
      sSup (bLower '' Iic d) = l ∧ sInf (bUpper '' Ici d) = u ∧ p d ∈ Icc l u) := by
  have hmemL : bLower d ∈ bLower '' Iic d := mem_image_of_mem _ (mem_Iic.mpr le_rfl)
  have hmemU : bUpper d ∈ bUpper '' Ici d := mem_image_of_mem _ (mem_Ici.mpr le_rfl)
  have hneL : (bLower '' Iic d).Nonempty := ⟨_, hmemL⟩
  have hneU : (bUpper '' Ici d).Nonempty := ⟨_, hmemU⟩
  have hub : ∀ y ∈ bLower '' Iic d, y ≤ p d := by
    intro y hy
    obtain ⟨d', hd', rfl⟩ := hy
    have hle : d' ≤ d := mem_Iic.mp hd'
    exact ((hb d').1).trans (hmono hle)
  have hlb : ∀ y ∈ bUpper '' Ici d, p d ≤ y := by
    intro y hy
    obtain ⟨d', hd', rfl⟩ := hy
    have hle : d ≤ d' := mem_Ici.mp hd'
    exact (hmono hle).trans (hb d').2
  have hbddL : BddAbove (bLower '' Iic d) := ⟨p d, hub⟩
  have hbddU : BddBelow (bUpper '' Ici d) := ⟨p d, hlb⟩
  have hsup_le : sSup (bLower '' Iic d) ≤ p d := csSup_le hneL hub
  have hle_inf : p d ≤ sInf (bUpper '' Ici d) := le_csInf hneU hlb
  have hlo_le : bLower d ≤ sSup (bLower '' Iic d) := le_csSup hbddL hmemL
  have hhi_le : sInf (bUpper '' Ici d) ≤ bUpper d := csInf_le hbddU hmemU
  have hmem : p d ∈ Icc (sSup (bLower '' Iic d)) (sInf (bUpper '' Ici d)) :=
    ⟨hsup_le, hle_inf⟩
  have hsub : Icc (sSup (bLower '' Iic d)) (sInf (bUpper '' Ici d)) ⊆
      Icc (bLower d) (bUpper d) := by
    intro x hx
    exact ⟨hlo_le.trans hx.1, hx.2.trans hhi_le⟩
  have hlow : bLower d < sSup (bLower '' Iic d) ↔
      ∃ d' < d, bLower d < bLower d' := by
    constructor
    · intro hlt
      by_contra hcon
      rw [not_exists] at hcon
      have hubd : ∀ y ∈ bLower '' Iic d, y ≤ bLower d := by
        intro y hy
        obtain ⟨d', hd', rfl⟩ := hy
        have hle : d' ≤ d := mem_Iic.mp hd'
        rcases eq_or_lt_of_le hle with rfl | hlt'
        · exact le_rfl
        · have h := hcon d'
          rw [not_and] at h
          exact le_of_not_gt (h hlt')
      have hle' : sSup (bLower '' Iic d) ≤ bLower d := csSup_le hneL hubd
      exact absurd hle' (not_le_of_gt hlt)
    · intro hex
      obtain ⟨d', hd', hlt'⟩ := hex
      have hmem : bLower d' ∈ bLower '' Iic d :=
        mem_image_of_mem _ (mem_Iic.mpr (le_of_lt hd'))
      exact hlt'.trans_le (le_csSup hbddL hmem)
  have hhigh : sInf (bUpper '' Ici d) < bUpper d ↔
      ∃ d' > d, bUpper d' < bUpper d := by
    constructor
    · intro hlt
      by_contra hcon
      rw [not_exists] at hcon
      have hlbd : ∀ y ∈ bUpper '' Ici d, bUpper d ≤ y := by
        intro y hy
        obtain ⟨d', hd', rfl⟩ := hy
        have hle : d ≤ d' := mem_Ici.mp hd'
        rcases eq_or_lt_of_le hle with rfl | hlt'
        · exact le_rfl
        · have h := hcon d'
          rw [not_and] at h
          exact le_of_not_gt (h hlt')
      have hle' : bUpper d ≤ sInf (bUpper '' Ici d) := le_csInf hneU hlbd
      exact absurd hle' (not_le_of_gt hlt)
    · intro hex
      obtain ⟨d', hd', hlt'⟩ := hex
      have hmem : bUpper d' ∈ bUpper '' Ici d :=
        mem_image_of_mem _ (mem_Ici.mpr (le_of_lt hd'))
      exact (csInf_le hbddU hmem).trans_lt hlt'
  have hor : (bLower d < sSup (bLower '' Iic d) ∨
      sInf (bUpper '' Ici d) < bUpper d) ↔
      (∃ d' < d, bLower d < bLower d') ∨ (∃ d' > d, bUpper d' < bUpper d) := by
    constructor
    · rintro (h | h)
      · exact Or.inl (hlow.mp h)
      · exact Or.inr (hhigh.mp h)
    · rintro (h | h)
      · exact Or.inl (hlow.mpr h)
      · exact Or.inr (hhigh.mpr h)
  have hwidth : sInf (bUpper '' Ici d) - sSup (bLower '' Iic d) <
      bUpper d - bLower d ↔
      (bLower d < sSup (bLower '' Iic d) ∨
        sInf (bUpper '' Ici d) < bUpper d) := by
    constructor
    · intro hlt
      by_contra hcon
      rw [not_or] at hcon
      rw [not_lt, not_lt] at hcon
      have e1 : sSup (bLower '' Iic d) = bLower d := le_antisymm hcon.1 hlo_le
      have e2 : sInf (bUpper '' Ici d) = bUpper d := le_antisymm hhi_le hcon.2
      rw [e1, e2] at hlt
      exact absurd hlt (lt_irrefl _)
    · intro h
      rcases h with h | h
      · linarith [hlo_le, hhi_le, h]
      · linarith [hlo_le, hhi_le, h]
  have hssubset : Icc (sSup (bLower '' Iic d)) (sInf (bUpper '' Ici d)) ⊂
      Icc (bLower d) (bUpper d) ↔
      (bLower d < sSup (bLower '' Iic d) ∨
        sInf (bUpper '' Ici d) < bUpper d) := by
    rw [Set.ssubset_iff_subset_ne]
    constructor
    · intro h
      by_contra hcon
      rw [not_or] at hcon
      rw [not_lt, not_lt] at hcon
      have e1 : sSup (bLower '' Iic d) = bLower d := le_antisymm hcon.1 hlo_le
      have e2 : sInf (bUpper '' Ici d) = bUpper d := le_antisymm hhi_le hcon.2
      apply h.2
      rw [e1, e2]
    · intro h
      refine ⟨hsub, ?_⟩
      rcases h with h | h
      · intro heq
        have hab : bLower d ≤ bUpper d := (hb d).1.trans (hb d).2
        have hmem : bLower d ∈
            Icc (sSup (bLower '' Iic d)) (sInf (bUpper '' Ici d)) := by
          rw [heq]
          exact ⟨le_rfl, hab⟩
        exact absurd hmem.1 (not_le_of_gt h)
      · intro heq
        have hab : bLower d ≤ bUpper d := (hb d).1.trans (hb d).2
        have hmem : bUpper d ∈
            Icc (sSup (bLower '' Iic d)) (sInf (bUpper '' Ici d)) := by
          rw [heq]
          exact ⟨hab, le_rfl⟩
        exact absurd hmem.2 (not_le_of_gt h)
  have hgreat : ∀ l u, IsGreatest (bLower '' Iic d) l →
      IsLeast (bUpper '' Ici d) u →
      sSup (bLower '' Iic d) = l ∧ sInf (bUpper '' Ici d) = u ∧ p d ∈ Icc l u := by
    intro l u hl hu
    have e1 : sSup (bLower '' Iic d) = l := hl.isLUB.csSup_eq hneL
    have e2 : sInf (bUpper '' Ici d) = u := hu.isGLB.csInf_eq hneU
    refine ⟨e1, e2, ?_⟩
    rw [← e1, ← e2]
    exact hmem
  exact ⟨hneL, hbddL, hneU, hbddU, hmem, hlo_le, hhi_le, hsub,
    hwidth.trans hor, hssubset.trans hor, hgreat⟩

/-- Testing and temporal monotonicity bounds for cumulative infection.
The measurable events `C d`, `T d`, and `R d` describe infection, testing, and a positive
result by date `d`, with at most one test per person and `R d ⊆ T d`.
Perfect specificity is expressed as zero mass of false positives, so dates with no positive
tests are included. Conditional probabilities use `ProbabilityTheory.cond`, which gives zero
on a conditioning event of zero mass. The complement identity for the positivity rate is
therefore asserted only when the tested population has positive mass. The
`tested_upper_of_positiveResults` helper reuses the selective-testing prerequisite on its
positive-result domain.

At each date `d`, write `P` for `μ` and `π d = P(R d | T d)` for the positivity rate, and assume
that the infection rate among the tested negatives satisfies
`P(C d | T d ∩ (R d)ᶜ) ∈ [L₁₀ d, U₁₀ d]`, that testing monotonicity
`P(C d | (T d)ᶜ) ≤ P(C d | T d)` holds, and that infection is cumulative, `C d' ⊆ C d` for
`d' ≤ d`.
Testing monotonicity makes `[0, U₀ d]` a valid interval for infection among the untested,
where `U₀ d = π d + U₁₀ d * (1 - π d) = U₁₀ d + (1 - U₁₀ d) * π d`.
The displayed population endpoints `lower d` and `upper d` are valid bounds.

Dates range over an arbitrary linear order. Temporal refinement uses the supremum of earlier
lower bounds and the infimum of later upper bounds, as in the monotone instrumental-variable
bound. Their sets are nonempty because they include the current date and are bounded in the
required directions by the current infection probability. When extrema are attained, these
are exactly the displayed maximum and minimum. The refined interval is contained in the
original interval and has strictly smaller width (equivalently, is a proper subset) exactly
when an earlier lower bound is higher or a later upper bound is lower.

Sources: C. F. Manski and F. Molinari, "Estimating the COVID-19 infection rate: anatomy of an
inference problem", Journal of Econometrics 220(1) (2021), 181–192, Section 2.2,
Equations 8–13, https://doi.org/10.1016/j.jeconom.2020.04.041;
C. F. Manski and J. V. Pepper, "Monotone instrumental variables: with an application to the
returns to schooling", Econometrica 68(4) (2000), 997–1010, Proposition 1,
https://doi.org/10.1111/1468-0262.00144. -/
public theorem infectionRate_bounds_testing_temporalMonotonicity
    {Ω D : Type*} [MeasurableSpace Ω] [LinearOrder D]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (C T R : D → Set Ω)
    (L₁₀ U₁₀ : D → ℝ)
    (hC : ∀ d, MeasurableSet (C d)) (hT : ∀ d, MeasurableSet (T d))
    (hR : ∀ d, MeasurableSet (R d)) (hRT : ∀ d, R d ⊆ T d)
    (hspec : ∀ d, μ.real (R d \ C d) = 0)
    (h₁₀ : ∀ d, μ[|T d ∩ (R d)ᶜ].real (C d) ∈ Icc (L₁₀ d) (U₁₀ d))
    (htesting : ∀ d, μ[|(T d)ᶜ].real (C d) ≤ μ[|T d].real (C d))
    (hcumulative : ∀ d' d, d' ≤ d → C d' ⊆ C d) :
    let π := fun d => μ[|T d].real (R d)
    let U₀ := fun d => π d + U₁₀ d * (1 - π d)
    let lower := fun d => μ.real (R d) + L₁₀ d * (1 - π d) * μ.real (T d)
    let upper := fun d => μ.real (R d) + U₁₀ d * (1 - π d) * μ.real (T d) +
      U₀ d * μ.real ((T d)ᶜ)
    (∀ d,
      μ.real (R d) = π d * μ.real (T d) ∧
      (0 < μ.real (T d) → μ[|T d].real ((R d)ᶜ) = 1 - π d) ∧
      U₀ d = U₁₀ d + (1 - U₁₀ d) * π d ∧
      μ[|T d].real (C d) ∈
        Icc (π d + L₁₀ d * (1 - π d)) (U₀ d) ∧
      μ[|(T d)ᶜ].real (C d) ∈ Icc 0 (U₀ d) ∧
      μ.real (C d) ∈ Icc (lower d) (upper d)) ∧
    Monotone (fun d => μ.real (C d)) ∧
    (∀ (bLower bUpper : D → ℝ),
      (∀ d, μ.real (C d) ∈ Icc (bLower d) (bUpper d)) → ∀ d,
      let past := bLower '' Iic d
      let future := bUpper '' Ici d
      let refinedLower := sSup past
      let refinedUpper := sInf future
      past.Nonempty ∧ BddAbove past ∧ future.Nonempty ∧ BddBelow future ∧
      μ.real (C d) ∈ Icc refinedLower refinedUpper ∧
      bLower d ≤ refinedLower ∧ refinedUpper ≤ bUpper d ∧
      Icc refinedLower refinedUpper ⊆ Icc (bLower d) (bUpper d) ∧
      (refinedUpper - refinedLower < bUpper d - bLower d ↔
        (∃ d' < d, bLower d < bLower d') ∨
        (∃ d' > d, bUpper d' < bUpper d)) ∧
      (Icc refinedLower refinedUpper ⊂ Icc (bLower d) (bUpper d) ↔
        (∃ d' < d, bLower d < bLower d') ∨
        (∃ d' > d, bUpper d' < bUpper d)) ∧
      (∀ l u, IsGreatest past l → IsLeast future u →
        refinedLower = l ∧ refinedUpper = u ∧ μ.real (C d) ∈ Icc l u)) := by
  have hmono : Monotone (fun d => μ.real (C d)) := by
    intro a b hab
    exact measureReal_mono (hcumulative a b hab)
  intro π U₀ lower upper
  refine ⟨fun d => perDate_bounds μ C T R L₁₀ U₁₀ d (hC d) (hT d) (hR d) (hRT d)
    (hspec d) (h₁₀ d) (htesting d), hmono, fun bLower bUpper hb d =>
    temporal_bounds (fun d => μ.real (C d)) hmono bLower bUpper hb d⟩

end Domains.Biology.Epidemiology.TestingTemporalMonotonicity
