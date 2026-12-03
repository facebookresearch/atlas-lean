/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Real
import MathlibExt.Probability.Statistics.ProbabilityRaising
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Infection-rate bounds under selective testing

Fix a date `d` and a population, a probability space `(Ω, μ)`. Let `C`, `T` and `R` be the
measurable events that a person has been infected by `d`, has been tested by `d` (at most once)
and has received a positive result by `d`, with `R ⊆ T`. Surveillance reveals the testing rate
`P(T)` and the positivity rate `P(R | T)` among the tested; the target is the infection rate
`P(C)`. Conditional probabilities are those of `ProbabilityTheory.cond`, read as real numbers
(`μ[|B].real A`), so that a conditional probability given an event of probability `0` is `0`.

If positive results are always correct, `P(C | R) = 1`, and the infection rates among the
untested and among the tested negatives lie in credible intervals,
`P(C | Tᶜ) ∈ [L₀, U₀]` and `P(C | T ∩ Rᶜ) ∈ [L₁₀, U₁₀]`, the law of total probability gives

`P(R) + L₀ P(Tᶜ) + L₁₀ P(Rᶜ | T) P(T) ≤ P(C) ≤ P(R) + U₀ P(Tᶜ) + U₁₀ P(Rᶜ | T) P(T)`.

## Main results

* `infectionRate_bounds`: under these assumptions, the equivalence of `P(C | R) = 1` with
  specificity one on the tested, `P(Rᶜ | T ∩ Cᶜ) = 1`, when `P(T ∩ Cᶜ) > 0`, the bound above, the
  identity `P(R) = P(R | T) P(T)`, the width `(U₁₀ - L₁₀) P(Rᶜ | T) P(T) + (U₀ - L₀) P(Tᶜ)` of
  the interval, which is at least `P(Tᶜ)` when `U₀ - L₀ = 1`, the interval
  `[P(R | T) + L₁₀ P(Rᶜ | T), P(R | T) + U₁₀ P(Rᶜ | T)]` for the infection rate `P(C | T)` of the
  tested, which equals `P(C)` when `C` is independent of `T`, and the sharpness of the bound when
  `0 ≤ L₀`, `U₀ ≤ 1`, `0 ≤ L₁₀` and `U₁₀ ≤ 1`: every value between the two bounds is the
  infection rate of a population with the same surveillance data that satisfies the same
  assumptions.
* `measureReal_eq_strata`: for a finite measure, measurable `T` and `R` with `R ⊆ T` and any `C`,
  `P(C) = P(C ∩ R) + P(C ∩ Tᶜ) + P(C ∩ T ∩ Rᶜ)`.
* `cond_real_eq_one_iff`: for a finite measure, measurable `C`, `T` and `R` with `R ⊆ T`,
  `P(R) > 0` and `P(T ∩ Cᶜ) > 0`, `P(C | R) = 1` exactly when `P(Rᶜ | T ∩ Cᶜ) = 1`.
* `measureReal_mem_Icc_of_strata`: for a finite measure, measurable `T` and `R` with `R ⊆ T` and
  any `C`, the bound with `P(T ∩ Rᶜ)` in place of `P(Rᶜ | T) P(T)` under the assumptions
  multiplied by the probabilities of their strata, `P(C ∩ R) = P(R)`,
  `L₀ P(Tᶜ) ≤ P(C ∩ Tᶜ) ≤ U₀ P(Tᶜ)` and `L₁₀ P(T ∩ Rᶜ) ≤ P(C ∩ T ∩ Rᶜ) ≤ U₁₀ P(T ∩ Rᶜ)`; these
  need no conditional probability and also hold for strata of probability `0`.

## References

* C. F. Manski and F. Molinari, "Estimating the COVID-19 infection rate: anatomy of an inference
  problem", *Journal of Econometrics* 220(1) (2021), 181–192, Section 2.1, Equations (1)–(6),
  and Section 2.2, the worst case and Equation (7).
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.SelectiveTestingInfectionBounds

open MeasureTheory ProbabilityTheory Set

variable {Ω : Type*} [MeasurableSpace Ω]

-- A real conditional probability times the probability of the conditioning event.
private lemma cond_real_mul (μ : Measure Ω) [IsFiniteMeasure μ] {s : Set Ω}
    (hs : MeasurableSet s) (t : Set Ω) : μ[|s].real t * μ.real s = μ.real (s ∩ t) := by
  simp only [measureReal_def, ← ENNReal.toReal_mul, cond_mul_eq_inter hs t μ]

-- The law of total probability over the positives `R`, the untested `Tᶜ` and the tested
-- negatives `T ∩ Rᶜ`.
lemma measureReal_eq_strata (μ : Measure Ω) [IsFiniteMeasure μ] {C T R : Set Ω}
    (hT : MeasurableSet T) (hR : MeasurableSet R) (hRT : R ⊆ T) :
    μ.real C = μ.real (C ∩ R) + μ.real (C ∩ Tᶜ) + μ.real (C ∩ (T ∩ Rᶜ)) := by
  have h₁ := measureReal_inter_add_sdiff (μ := μ) (s := C) hT
  have h₂ := measureReal_inter_add_sdiff (μ := μ) (s := C ∩ T) hR
  rw [inter_assoc, inter_eq_right.mpr hRT, sdiff_eq, inter_assoc] at h₂
  rw [sdiff_eq] at h₁
  linarith

-- The bound with each assumption multiplied by the probability of its stratum.
lemma measureReal_mem_Icc_of_strata (μ : Measure Ω) [IsFiniteMeasure μ] {C T R : Set Ω}
    (hT : MeasurableSet T) (hR : MeasurableSet R) (hRT : R ⊆ T) {L₀ U₀ L₁₀ U₁₀ : ℝ}
    (hspec : μ.real (C ∩ R) = μ.real R)
    (h₀ : L₀ * μ.real Tᶜ ≤ μ.real (C ∩ Tᶜ) ∧ μ.real (C ∩ Tᶜ) ≤ U₀ * μ.real Tᶜ)
    (h₁₀ : L₁₀ * μ.real (T ∩ Rᶜ) ≤ μ.real (C ∩ (T ∩ Rᶜ)) ∧
      μ.real (C ∩ (T ∩ Rᶜ)) ≤ U₁₀ * μ.real (T ∩ Rᶜ)) :
    μ.real C ∈ Icc (μ.real R + L₀ * μ.real Tᶜ + L₁₀ * μ.real (T ∩ Rᶜ))
      (μ.real R + U₀ * μ.real Tᶜ + U₁₀ * μ.real (T ∩ Rᶜ)) := by
  rw [measureReal_eq_strata μ (C := C) hT hR hRT, hspec]
  constructor <;> linarith [h₀.1, h₀.2, h₁₀.1, h₁₀.2]

-- Positive results are always correct exactly when specificity on the tested is one.
lemma cond_real_eq_one_iff (μ : Measure Ω) [IsFiniteMeasure μ] {C T R : Set Ω}
    (hC : MeasurableSet C) (hT : MeasurableSet T) (hR : MeasurableSet R) (hRT : R ⊆ T)
    (hRpos : 0 < μ.real R) (hTC : 0 < μ.real (T ∩ Cᶜ)) :
    μ[|R].real C = 1 ↔ μ[|T ∩ Cᶜ].real Rᶜ = 1 := by
  have e₁ := cond_real_mul μ hR C
  have e₂ := cond_real_mul μ (hT.inter hC.compl) Rᶜ
  have s₁ := measureReal_inter_add_sdiff (μ := μ) (s := R) hC
  have s₂ := measureReal_inter_add_sdiff (μ := μ) (s := T ∩ Cᶜ) hR
  have e₃ : T ∩ Cᶜ ∩ R = R \ C := by
    rw [sdiff_eq, inter_right_comm, inter_eq_right.mpr hRT, inter_comm]
  rw [e₃] at s₂
  simp only [sdiff_eq] at s₁ s₂
  constructor
  · intro h
    rw [h, one_mul] at e₁
    refine mul_right_cancel₀ hTC.ne' ?_
    rw [e₂]
    linarith
  · intro h
    rw [h, one_mul] at e₂
    refine mul_right_cancel₀ hRpos.ne' ?_
    rw [e₁]
    linarith

/-! ### A population on `Bool × Bool × Bool` with prescribed strata -/

-- The events of infection, testing and a positive result on `Bool × Bool × Bool`.
private def infectedSet : Set (Bool × Bool × Bool) := {x | x.1 = true}
private def testedSet : Set (Bool × Bool × Bool) := {x | x.2.1 = true}
private def positiveSet : Set (Bool × Bool × Bool) := {x | x.2.1 = true ∧ x.2.2 = true}

-- The law with probabilities `r`, `n` and `u` of a positive result, a negative result and no
-- test, and infection probabilities `1`, `p₁₀` and `p₀` in these strata.
private noncomputable def law (r n u p₀ p₁₀ : ℝ) : Measure (Bool × Bool × Bool) :=
  r.toNNReal • Measure.dirac (true, true, true) +
    (p₁₀ * n).toNNReal • Measure.dirac (true, true, false) +
    ((1 - p₁₀) * n).toNNReal • Measure.dirac (false, true, false) +
    (p₀ * u).toNNReal • Measure.dirac (true, false, false) +
    ((1 - p₀) * u).toNNReal • Measure.dirac (false, false, false)

private lemma real_add_apply {α : Type*} [MeasurableSpace α] (μ₁ μ₂ : Measure α)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (s : Set α) :
    (μ₁ + μ₂).real s = μ₁.real s + μ₂.real s := by
  simp only [measureReal_def, add_apply]
  exact ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)

private lemma law_real_apply {r n u p₀ p₁₀ : ℝ} (hr : 0 ≤ r) (hn : 0 ≤ n) (hu : 0 ≤ u)
    (hp₀ : p₀ ∈ Icc (0 : ℝ) 1) (hp₁₀ : p₁₀ ∈ Icc (0 : ℝ) 1) (s : Set (Bool × Bool × Bool)) :
    (law r n u p₀ p₁₀).real s =
      r * s.indicator 1 (true, true, true) + p₁₀ * n * s.indicator 1 (true, true, false) +
        (1 - p₁₀) * n * s.indicator 1 (false, true, false) +
        p₀ * u * s.indicator 1 (true, false, false) +
        (1 - p₀) * u * s.indicator 1 (false, false, false) := by
  have h₁ : 0 ≤ p₁₀ * n := mul_nonneg hp₁₀.1 hn
  have h₂ : 0 ≤ (1 - p₁₀) * n := mul_nonneg (sub_nonneg.2 hp₁₀.2) hn
  have h₃ : 0 ≤ p₀ * u := mul_nonneg hp₀.1 hu
  have h₄ : 0 ≤ (1 - p₀) * u := mul_nonneg (sub_nonneg.2 hp₀.2) hu
  simp only [law, real_add_apply, measureReal_nnreal_smul_apply, Measure.dirac_real_apply,
    Real.coe_toNNReal _ hr, Real.coe_toNNReal _ h₁, Real.coe_toNNReal _ h₂,
    Real.coe_toNNReal _ h₃, Real.coe_toNNReal _ h₄]

-- Any pair of infection probabilities in `[0, 1]` for the two unobserved strata is realised.
private lemma exists_law {r n u p₀ p₁₀ : ℝ} (hr : 0 < r) (hn : 0 ≤ n) (hu : 0 ≤ u)
    (hsum : r + n + u = 1) (hp₀ : p₀ ∈ Icc (0 : ℝ) 1) (hp₁₀ : p₁₀ ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (law r n u p₀ p₁₀) ∧
      (law r n u p₀ p₁₀).real testedSet = r + n ∧
      (law r n u p₀ p₁₀)[|testedSet].real positiveSet = r / (r + n) ∧
      (law r n u p₀ p₁₀)[|positiveSet].real infectedSet = 1 ∧
      (law r n u p₀ p₁₀)[|testedSetᶜ].real infectedSet = p₀ * u / u ∧
      (law r n u p₀ p₁₀)[|testedSet ∩ positiveSetᶜ].real infectedSet = p₁₀ * n / n ∧
      (law r n u p₀ p₁₀).real infectedSet = r + p₁₀ * n + p₀ * u := by
  have hmeas (s : Set (Bool × Bool × Bool)) : MeasurableSet s := s.toFinite.measurableSet
  have happ := law_real_apply hr.le hn hu hp₀ hp₁₀
  have hfin : IsFiniteMeasure (law r n u p₀ p₁₀) := by unfold law; infer_instance
  refine ⟨⟨?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : (law r n u p₀ p₁₀).real univ = 1 := by
      rw [happ]
      simp only [indicator_univ, Pi.one_apply, mul_one]
      linarith
    rw [measureReal_def, ENNReal.toReal_eq_one_iff] at h
    exact h
  all_goals
    try rw [ProbabilityRaising.condReal_apply (hmeas _)]
    simp only [happ, infectedSet, testedSet, positiveSet, mem_inter_iff, mem_compl_iff,
      mem_ofPred_eq, indicator_apply, Pi.one_apply, and_self, and_true, and_false,
      not_true_eq_false, not_false_eq_true, Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero,
      add_zero, zero_add]
  all_goals first | ring1 | exact div_self hr.ne'

/-- **Infection-rate bounds under selective testing.** Let `μ` be a probability measure on a
population `Ω` and, for a date `d`, let `C`, `T` and `R` be the measurable events `C_d = 1`,
`T_d = 1` and `R_d = 1` that a person has been infected by `d`, has been tested by `d` (at most
once) and has received a positive result by `d`, with `R ⊆ T`. Write `P(A | B)` for the
conditional probability `μ[|B].real A` (`ProbabilityTheory.cond`), which is `0` when `P(B) = 0`.
Assume that positive results are always correct, `P(C | R) = 1` (so `P(R) > 0`), and that
`P(C | Tᶜ) ∈ [L₀, U₀]` and `P(C | T ∩ Rᶜ) ∈ [L₁₀, U₁₀]`. Let
`lower = P(R) + L₀ P(Tᶜ) + L₁₀ P(Rᶜ | T) P(T)` and
`upper = P(R) + U₀ P(Tᶜ) + U₁₀ P(Rᶜ | T) P(T)`. Then:

* if `P(T ∩ Cᶜ) > 0`, the assumption `P(C | R) = 1` is equivalent to specificity one on the
  tested, `P(Rᶜ | T ∩ Cᶜ) = 1`;
* `P(R) = P(R | T) P(T)`, and `lower ≤ P(C) ≤ upper`;
* the width of the interval is `upper - lower = (U₁₀ - L₁₀) P(Rᶜ | T) P(T) + (U₀ - L₀) P(Tᶜ)`,
  and if `U₀ - L₀ = 1`, then `upper - lower ≥ P(Tᶜ)`;
* `P(C | T) ∈ [P(R | T) + L₁₀ P(Rᶜ | T), P(R | T) + U₁₀ P(Rᶜ | T)]`, and under random testing,
  `C` independent of `T`, `P(C) = P(C | T)`;
* the bounds are sharp: if `0 ≤ L₀`, `U₀ ≤ 1`, `0 ≤ L₁₀` and `U₁₀ ≤ 1`, then for every `p` with
  `lower ≤ p ≤ upper` there is a population, a probability space `(Ω', ν)` with measurable
  events `C'`, `T'` and `R'` and `R' ⊆ T'`, with the same surveillance data,
  `ν(T') = P(T)` and `ν(R' | T') = P(R | T)`, that satisfies the same assumptions,
  `ν(C' | R') = 1`, `ν(C' | T'ᶜ) ∈ [L₀, U₀]` and `ν(C' | T' ∩ R'ᶜ) ∈ [L₁₀, U₁₀]`, and whose
  infection rate is `ν(C') = p`.

C. F. Manski and F. Molinari, "Estimating the COVID-19 infection rate: anatomy of an inference
problem", *Journal of Econometrics* 220(1) (2021), 181–192, Section 2.1, Equations (1)–(6), and
Section 2.2, the worst case and Equation (7), for all but the sharpness. -/
theorem infectionRate_bounds (μ : Measure Ω) [IsProbabilityMeasure μ] {C T R : Set Ω}
    (hC : MeasurableSet C) (hT : MeasurableSet T) (hR : MeasurableSet R) (hRT : R ⊆ T)
    {L₀ U₀ L₁₀ U₁₀ : ℝ} (hspec : μ[|R].real C = 1) (h₀ : μ[|Tᶜ].real C ∈ Icc L₀ U₀)
    (h₁₀ : μ[|T ∩ Rᶜ].real C ∈ Icc L₁₀ U₁₀) :
    let lower := μ.real R + L₀ * μ.real Tᶜ + L₁₀ * μ[|T].real Rᶜ * μ.real T
    let upper := μ.real R + U₀ * μ.real Tᶜ + U₁₀ * μ[|T].real Rᶜ * μ.real T
    ((0 < μ.real (T ∩ Cᶜ) → (μ[|R].real C = 1 ↔ μ[|T ∩ Cᶜ].real Rᶜ = 1)) ∧
        μ.real R = μ[|T].real R * μ.real T ∧ lower ≤ μ.real C ∧ μ.real C ≤ upper) ∧
      (upper - lower = (U₁₀ - L₁₀) * μ[|T].real Rᶜ * μ.real T + (U₀ - L₀) * μ.real Tᶜ ∧
        (U₀ - L₀ = 1 → μ.real Tᶜ ≤ upper - lower)) ∧
      (μ[|T].real C ∈ Icc (μ[|T].real R + L₁₀ * μ[|T].real Rᶜ)
          (μ[|T].real R + U₁₀ * μ[|T].real Rᶜ) ∧
        (IndepSet C T μ → μ.real C = μ[|T].real C)) ∧
      (0 ≤ L₀ → U₀ ≤ 1 → 0 ≤ L₁₀ → U₁₀ ≤ 1 → ∀ p ∈ Icc lower upper,
        ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (ν : Measure Ω') (C' T' R' : Set Ω'),
          IsProbabilityMeasure ν ∧ MeasurableSet C' ∧ MeasurableSet T' ∧ MeasurableSet R' ∧
          R' ⊆ T' ∧ ν.real T' = μ.real T ∧ ν[|T'].real R' = μ[|T].real R ∧
          ν[|R'].real C' = 1 ∧ ν[|T'ᶜ].real C' ∈ Icc L₀ U₀ ∧
          ν[|T' ∩ R'ᶜ].real C' ∈ Icc L₁₀ U₁₀ ∧ ν.real C' = p) := by
  intro lower upper
  -- Positive results have positive probability, by the specificity assumption.
  have hRpos : 0 < μ.real R := by
    refine measureReal_nonneg.lt_of_ne fun h ↦ ?_
    have hR0 : μ R = 0 := (measureReal_eq_zero_iff (measure_ne_top μ R)).1 h.symm
    simp [cond_eq_zero_of_meas_eq_zero hR0] at hspec
  have hTR : T ∩ R = R := inter_eq_right.mpr hRT
  have hPR : μ[|T].real R * μ.real T = μ.real R := by rw [cond_real_mul μ hT, hTR]
  have hTpos : 0 < μ.real T := hRpos.trans_le (measureReal_mono hRT)
  have hn : μ[|T].real Rᶜ * μ.real T = μ.real (T ∩ Rᶜ) := cond_real_mul μ hT _
  have hTR' : μ.real T = μ.real R + μ.real (T ∩ Rᶜ) := by
    have := measureReal_inter_add_sdiff (μ := μ) (s := T) hR
    rw [hTR, sdiff_eq] at this
    linarith
  have hspec' : μ.real (C ∩ R) = μ.real R := by
    have := cond_real_mul μ hR C
    rw [hspec, one_mul, inter_comm] at this
    exact this.symm
  have hC₀ : μ[|Tᶜ].real C * μ.real Tᶜ = μ.real (C ∩ Tᶜ) := by
    rw [cond_real_mul μ hT.compl, inter_comm]
  have hC₁₀ : μ[|T ∩ Rᶜ].real C * μ.real (T ∩ Rᶜ) = μ.real (C ∩ (T ∩ Rᶜ)) := by
    rw [cond_real_mul μ (hT.inter hR.compl), inter_comm]
  have hbound := measureReal_mem_Icc_of_strata μ hT hR hRT hspec'
    (L₀ := L₀) (U₀ := U₀) (L₁₀ := L₁₀) (U₁₀ := U₁₀)
    ⟨hC₀ ▸ mul_le_mul_of_nonneg_right h₀.1 measureReal_nonneg,
      hC₀ ▸ mul_le_mul_of_nonneg_right h₀.2 measureReal_nonneg⟩
    ⟨hC₁₀ ▸ mul_le_mul_of_nonneg_right h₁₀.1 measureReal_nonneg,
      hC₁₀ ▸ mul_le_mul_of_nonneg_right h₁₀.2 measureReal_nonneg⟩
  have hlower : lower = μ.real R + L₀ * μ.real Tᶜ + L₁₀ * μ.real (T ∩ Rᶜ) := by
    simp only [lower, mul_assoc, hn]
  have hupper : upper = μ.real R + U₀ * μ.real Tᶜ + U₁₀ * μ.real (T ∩ Rᶜ) := by
    simp only [upper, mul_assoc, hn]
  have hwidth :
      upper - lower = (U₁₀ - L₁₀) * μ[|T].real Rᶜ * μ.real T + (U₀ - L₀) * μ.real Tᶜ := by
    simp only [lower, upper]
    ring
  -- The infection rate of the tested, by the law of total probability over `R` and `T ∩ Rᶜ`.
  have hCT : μ[|T].real C = μ[|T].real R + μ[|T ∩ Rᶜ].real C * μ[|T].real Rᶜ := by
    refine mul_right_cancel₀ hTpos.ne' ?_
    rw [add_mul, mul_assoc, hn, hC₁₀, hPR, cond_real_mul μ hT]
    have := measureReal_inter_add_sdiff (μ := μ) (s := T ∩ C) hR
    rw [inter_right_comm, hTR, inter_comm R C, hspec', sdiff_eq, inter_right_comm,
      inter_comm _ C] at this
    linarith
  refine ⟨⟨fun h ↦ cond_real_eq_one_iff μ hC hT hR hRT hRpos h, hPR.symm, hlower ▸ hbound.1,
    hupper ▸ hbound.2⟩, ⟨hwidth, fun h ↦ ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [hwidth, h, one_mul, le_add_iff_nonneg_left, mul_assoc]
    exact mul_nonneg (sub_nonneg.2 (h₁₀.1.trans h₁₀.2))
      (mul_nonneg measureReal_nonneg measureReal_nonneg)
  · rw [hCT]
    have hRc : 0 ≤ μ[|T].real Rᶜ := measureReal_nonneg
    exact ⟨by nlinarith [h₁₀.1], by nlinarith [h₁₀.2]⟩
  · intro hind
    have h := congrArg ENNReal.toReal hind.measure_inter_eq_mul
    rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def] at h
    refine mul_right_cancel₀ hTpos.ne' ?_
    rw [cond_real_mul μ hT, inter_comm, h]
  · intro hL₀ hU₀ hL₁₀ hU₁₀ p hp
    -- Move along the segment from the lower to the upper corner of the two boxes.
    set n := μ.real (T ∩ Rᶜ)
    set u := μ.real Tᶜ
    have hn0 : 0 ≤ n := measureReal_nonneg
    have hu0 : 0 ≤ u := measureReal_nonneg
    have hsum : μ.real R + n + u = 1 := by
      rw [← hTR', measureReal_add_measureReal_compl hT, probReal_univ]
    have hD : upper - lower = (U₁₀ - L₁₀) * n + (U₀ - L₀) * u := by
      rw [hlower, hupper]
      ring
    have hD0 : 0 ≤ upper - lower := by linarith [hp.1, hp.2]
    obtain ⟨θ, hθ, hθp⟩ : ∃ θ ∈ Icc (0 : ℝ) 1, lower + θ * (upper - lower) = p := by
      rcases hD0.eq_or_lt with h | h
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith [hp.1, hp.2]⟩
      · refine ⟨(p - lower) / (upper - lower), ⟨div_nonneg (by linarith [hp.1]) h.le,
          (div_le_one h).2 (by linarith [hp.2])⟩, ?_⟩
        rw [div_mul_cancel₀ _ h.ne']
        ring
    have hL₀U₀ : L₀ ≤ U₀ := h₀.1.trans h₀.2
    have hL₁₀U₁₀ : L₁₀ ≤ U₁₀ := h₁₀.1.trans h₁₀.2
    set p₀ := L₀ + θ * (U₀ - L₀)
    set p₁₀ := L₁₀ + θ * (U₁₀ - L₁₀)
    have hp₀ : p₀ ∈ Icc L₀ U₀ := ⟨by nlinarith [hθ.1], by nlinarith [hθ.2]⟩
    have hp₁₀ : p₁₀ ∈ Icc L₁₀ U₁₀ := ⟨by nlinarith [hθ.1], by nlinarith [hθ.2]⟩
    obtain ⟨hprob, hT', hR', hspec'', hC₀', hC₁₀', hC'⟩ :=
      exists_law hRpos hn0 hu0 hsum ⟨hL₀.trans hp₀.1, hp₀.2.trans hU₀⟩
        ⟨hL₁₀.trans hp₁₀.1, hp₁₀.2.trans hU₁₀⟩
    have hmeas (s : Set (Bool × Bool × Bool)) : MeasurableSet s := s.toFinite.measurableSet
    refine ⟨Bool × Bool × Bool, inferInstance, law (μ.real R) n u p₀ p₁₀, infectedSet,
      testedSet, positiveSet, hprob, hmeas _, hmeas _, hmeas _, fun x hx ↦ hx.1, ?_, ?_, hspec'',
      ?_, ?_, ?_⟩
    · rw [hT', hTR']
    · rw [hR', ProbabilityRaising.condReal_apply hT, hTR, hTR']
    · rw [hC₀']
      rcases hu0.eq_or_lt with h | h
      · have h0 : μ[|Tᶜ].real C = 0 := by
          rw [ProbabilityRaising.condReal_apply hT.compl, show μ.real Tᶜ = 0 from h.symm, div_zero]
        rw [← h, div_zero]
        exact h0 ▸ h₀
      · rw [mul_div_cancel_right₀ _ h.ne']
        exact hp₀
    · rw [hC₁₀']
      rcases hn0.eq_or_lt with h | h
      · have h0 : μ[|T ∩ Rᶜ].real C = 0 := by
          rw [ProbabilityRaising.condReal_apply (hT.inter hR.compl),
            show μ.real (T ∩ Rᶜ) = 0 from h.symm, div_zero]
        rw [← h, div_zero]
        exact h0 ▸ h₁₀
      · rw [mul_div_cancel_right₀ _ h.ne']
        exact hp₁₀
    · rw [hC', ← hθp, hlower, hupper]
      ring

end Domains.Biology.Epidemiology.SelectiveTestingInfectionBounds
