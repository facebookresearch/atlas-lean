/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.GaltonWatson
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Free-binding-site offspring law for monogamous dynamic partnerships

This module derives the offspring distribution of a free infectious binding site from the jump
probabilities of the `n = 1` lifecycle in Lashari and Trapman (2018), Figure 2. It then proves the
closed forms in their Equations (7) and (8), the subsequent fixed-point display for the extinction
probability, and the comparison display after Eq. (9) in Section 3.2.

## Reference

A. A. Lashari and P. Trapman, "Branching process approach for epidemics in dynamic partnership
network", *Journal of Mathematical Biology* 76 (2018), 265--294,
<https://doi.org/10.1007/s00285-017-1147-0>.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.FreeBindingSiteOffspring

open MeasureTheory Set
open MathlibExt.Probability

/-- The positive root in Lashari--Trapman (2018), Eq. (2), of the stationary relation
`ρ F² = σ (1 - F)` from Eq. (1), where entrants have `Bin(1, 1 - F)` partners. -/
noncomputable def entryFreeFraction (ρ σ : ℝ) : ℝ :=
  (-σ + Real.sqrt (σ ^ 2 + 4 * ρ * σ)) / (2 * ρ)

/-- The stationary free-site fraction lies strictly between zero and one and satisfies Eq. (1). -/
theorem entryFreeFraction_spec {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) :
    entryFreeFraction ρ σ ∈ Ioo 0 1 ∧
      ρ * entryFreeFraction ρ σ ^ 2 = σ * (1 - entryFreeFraction ρ σ) := by
  have h1 : σ < Real.sqrt (σ ^ 2 + 4 * ρ * σ) := by
    rw [Real.lt_sqrt hσ.le]
    nlinarith
  have h2 : Real.sqrt (σ ^ 2 + 4 * ρ * σ) < σ + 2 * ρ := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ σ ^ 2 + 4 * ρ * σ by positivity)
  constructor
  · unfold entryFreeFraction
    constructor
    · apply div_pos <;> linarith
    · rw [div_lt_one (by linarith)]
      linarith
  · unfold entryFreeFraction
    set r := Real.sqrt (σ ^ 2 + 4 * ρ * σ)
    field_simp
    linear_combination hs

/-- The rate at which one free infectious binding site acquires a susceptible partner: partnership
formation at rate `ρ F`, plus pairing with entering individuals, who arrive partnered with
probability `1 - F`, at rate `μ (1 - F) / F` (Lashari--Trapman (2018), Section 2). -/
noncomputable def pairingRate (μ ρ F : ℝ) : ℝ :=
  ρ * F + μ * (1 - F) / F

/-- Probability that the owner of a free infectious site dies before the site forms a
partnership. -/
noncomputable def freeSiteDeathProb (μ ρ F : ℝ) : ℝ :=
  μ / (μ + pairingRate μ ρ F)

/-- Probability that a free infectious site forms a partnership before its owner dies. -/
noncomputable def freeSitePairProb (μ ρ F : ℝ) : ℝ :=
  pairingRate μ ρ F / (μ + pairingRate μ ρ F)

/-- In a susceptible--infectious partnership, the probability that separation or the susceptible
partner's death releases one infectious site before transmission or the infectious partner's
death. -/
noncomputable def susceptibleReleaseProb (μ σ β : ℝ) : ℝ :=
  (σ + μ) / (β + σ + 2 * μ)

/-- In a susceptible--infectious partnership, the probability that the infectious partner dies
before separation, transmission, or the susceptible partner's death. -/
noncomputable def infectiousPartnerDeathProb (μ σ β : ℝ) : ℝ :=
  μ / (β + σ + 2 * μ)

/-- In a susceptible--infectious partnership, the probability that transmission occurs before the
partnership ends or either partner dies. -/
noncomputable def transmissionProb (μ σ β : ℝ) : ℝ :=
  β / (β + σ + 2 * μ)

/-- In an infectious--infectious partnership, the probability that separation releases two
infectious sites before either partner dies. -/
noncomputable def infectedPairSeparationProb (μ σ : ℝ) : ℝ :=
  σ / (σ + 2 * μ)

/-- In an infectious--infectious partnership, the probability that one partner dies before
separation, leaving one infectious site. -/
noncomputable def infectedPairDeathProb (μ σ : ℝ) : ℝ :=
  2 * μ / (σ + 2 * μ)

/-- Probability, derived from the lifecycle in Figure 2, that one free infectious binding site
produces no free infectious sites. -/
noncomputable def lifecyclePZero (μ σ β ρ F : ℝ) : ℝ :=
  freeSiteDeathProb μ ρ F +
    freeSitePairProb μ ρ F * infectiousPartnerDeathProb μ σ β

/-- Probability, derived from the lifecycle in Figure 2, that one free infectious binding site
produces one free infectious site. -/
noncomputable def lifecyclePOne (μ σ β ρ F : ℝ) : ℝ :=
  freeSitePairProb μ ρ F *
    (susceptibleReleaseProb μ σ β +
      transmissionProb μ σ β * infectedPairDeathProb μ σ)

/-- Probability, derived from the lifecycle in Figure 2, that one free infectious binding site
produces two free infectious sites. -/
noncomputable def lifecyclePTwo (μ σ β ρ F : ℝ) : ℝ :=
  freeSitePairProb μ ρ F * transmissionProb μ σ β * infectedPairSeparationProb μ σ

/-- The law of the number `Y` of free infectious sites produced by one free infectious site, formed
from the competing-jump probabilities in Figure 2. -/
noncomputable def lifecycleOffspringLaw (μ σ β ρ F : ℝ) : Measure ℕ :=
  ENNReal.ofReal (lifecyclePZero μ σ β ρ F) • Measure.dirac 0 +
    ENNReal.ofReal (lifecyclePOne μ σ β ρ F) • Measure.dirac 1 +
    ENNReal.ofReal (lifecyclePTwo μ σ β ρ F) • Measure.dirac 2

/-- Closed form for `P(Y = 0)` in Lashari--Trapman (2018), Eq. (7). -/
noncomputable def pZero (μ σ β F : ℝ) : ℝ :=
  μ * (σ + μ + (β + μ) * F) /
    ((σ * (1 - F) + μ) * (β + σ + 2 * μ))

/-- Closed form for `P(Y = 1)` in Lashari--Trapman (2018), Eq. (7). -/
noncomputable def pOne (μ σ β F : ℝ) : ℝ :=
  (σ + μ) * ((σ + μ) * (σ + 2 * μ) + 2 * μ * β) * (1 - F) /
    ((σ * (1 - F) + μ) * (σ + 2 * μ) * (β + σ + 2 * μ))

/-- Closed form for `P(Y = 2)` in Lashari--Trapman (2018), Eq. (7). -/
noncomputable def pTwo (μ σ β F : ℝ) : ℝ :=
  σ * β * (σ + μ) * (1 - F) /
    ((σ * (1 - F) + μ) * (σ + 2 * μ) * (β + σ + 2 * μ))

/-- The Eq. (7) offspring law, concentrated on `0`, `1`, and `2`. -/
noncomputable def offspringLaw (μ σ β F : ℝ) : Measure ℕ :=
  ENNReal.ofReal (pZero μ σ β F) • Measure.dirac 0 +
    ENNReal.ofReal (pOne μ σ β F) • Measure.dirac 1 +
    ENNReal.ofReal (pTwo μ σ β F) • Measure.dirac 2

/-- The mean number of offspring in Lashari--Trapman (2018), Eq. (8). -/
noncomputable def reproductionNumber (μ σ β F : ℝ) : ℝ :=
  (σ + μ) ^ 2 * (σ + 2 * μ + 2 * β) * (1 - F) /
    ((σ * (1 - F) + μ) * (σ + 2 * μ) * (β + σ + 2 * μ))

/-- The extinction probability `q̂` of the free-site branching process in Lashari--Trapman
(2018), Section 3.2, displayed after the fixed-point equation following Eq. (8). -/
noncomputable def extinctionProbability (μ σ β F : ℝ) : ℝ :=
  min 1 (μ * (σ + 2 * μ) * (σ + μ + (β + μ) * F) /
    (σ * β * (σ + μ) * (1 - F)))

/-- Closed form of the individual-offspring reproduction number in Lashari--Trapman (2018),
Eq. (4), specialized to `n = 1`. -/
noncomputable def individualReproductionNumber (μ σ β F : ℝ) : ℝ :=
  β * (1 - F) * (σ + μ) ^ 2 /
    (μ * (σ + μ + μ * F) * (β + σ + 2 * μ))

/-- Closed form of the individual-offspring extinction probability in Lashari--Trapman (2018),
Eq. (5), in the supercritical case. -/
noncomputable def individualExtinctionProbability (μ σ R₀ : ℝ) : ℝ :=
  1 / R₀ - μ * (R₀ - 1) / ((σ + μ) * R₀)

section Probabilities

variable {μ σ β ρ F : ℝ}

private theorem pairingRate_pos (hμ : 0 < μ) (hρ : 0 < ρ) (hF0 : 0 < F) (hF1 : F < 1) :
    0 < pairingRate μ ρ F := by
  unfold pairingRate
  have hpair : 0 < ρ * F := mul_pos hρ hF0
  have hentry : 0 < μ * (1 - F) / F := by positivity
  linarith

private theorem pairingRate_eq_stationary (hF : F ≠ 0)
    (hstat : ρ * F ^ 2 = σ * (1 - F)) :
    pairingRate μ ρ F = (σ + μ) * (1 - F) / F := by
  unfold pairingRate
  field_simp
  linear_combination hstat

private theorem closedDenom_pos (hμ : 0 < μ) (hσ : 0 < σ) (hF : F < 1) :
    0 < σ * (1 - F) + μ := by
  have : 0 < σ * (1 - F) := mul_pos hσ (by linarith)
  linarith

private theorem lifecycle_probabilities_nonneg (hμ : 0 < μ) (hσ : 0 < σ) (hβ : 0 < β)
    (hρ : 0 < ρ) (hF0 : 0 < F) (hF1 : F < 1) :
    0 ≤ lifecyclePZero μ σ β ρ F ∧ 0 ≤ lifecyclePOne μ σ β ρ F ∧
      0 ≤ lifecyclePTwo μ σ β ρ F := by
  have hp := pairingRate_pos hμ hρ hF0 hF1
  unfold lifecyclePZero lifecyclePOne lifecyclePTwo freeSiteDeathProb freeSitePairProb
    susceptibleReleaseProb infectiousPartnerDeathProb transmissionProb infectedPairDeathProb
    infectedPairSeparationProb
  constructor
  · positivity
  constructor <;> positivity

/-- The three path probabilities from Figure 2 sum to one. -/
theorem lifecycle_probabilities_sum (hμ : 0 < μ) (hσ : 0 < σ) (hβ : 0 < β)
    (hρ : 0 < ρ) (hF0 : 0 < F) (hF1 : F < 1) :
    lifecyclePZero μ σ β ρ F + lifecyclePOne μ σ β ρ F +
      lifecyclePTwo μ σ β ρ F = 1 := by
  have hp := pairingRate_pos hμ hρ hF0 hF1
  unfold lifecyclePZero lifecyclePOne lifecyclePTwo freeSiteDeathProb freeSitePairProb
    susceptibleReleaseProb infectiousPartnerDeathProb transmissionProb infectedPairDeathProb
    infectedPairSeparationProb
  field_simp
  ring

/-- Stationarity converts the Figure 2 path probability for zero offspring into Eq. (7). -/
theorem lifecyclePZero_eq (hμ : 0 < μ) (hσ : 0 < σ) (hβ : 0 < β) (hρ : 0 < ρ)
    (hF0 : 0 < F) (hF1 : F < 1) (hstat : ρ * F ^ 2 = σ * (1 - F)) :
    lifecyclePZero μ σ β ρ F = pZero μ σ β F := by
  have hp := pairingRate_pos hμ hρ hF0 hF1
  have hd := closedDenom_pos hμ hσ hF1
  unfold lifecyclePZero freeSiteDeathProb freeSitePairProb infectiousPartnerDeathProb pZero
  rw [pairingRate_eq_stationary hF0.ne' hstat]
  field_simp
  ring

/-- Stationarity converts the Figure 2 path probability for one offspring into Eq. (7). -/
theorem lifecyclePOne_eq (hμ : 0 < μ) (hσ : 0 < σ) (hβ : 0 < β) (hρ : 0 < ρ)
    (hF0 : 0 < F) (hF1 : F < 1) (hstat : ρ * F ^ 2 = σ * (1 - F)) :
    lifecyclePOne μ σ β ρ F = pOne μ σ β F := by
  have hp := pairingRate_pos hμ hρ hF0 hF1
  have hd := closedDenom_pos hμ hσ hF1
  unfold lifecyclePOne freeSitePairProb susceptibleReleaseProb transmissionProb
    infectedPairDeathProb pOne
  rw [pairingRate_eq_stationary hF0.ne' hstat]
  field_simp
  ring

/-- Stationarity converts the Figure 2 path probability for two offspring into Eq. (7). -/
theorem lifecyclePTwo_eq (hμ : 0 < μ) (hσ : 0 < σ) (hβ : 0 < β) (hρ : 0 < ρ)
    (hF0 : 0 < F) (hF1 : F < 1) (hstat : ρ * F ^ 2 = σ * (1 - F)) :
    lifecyclePTwo μ σ β ρ F = pTwo μ σ β F := by
  have hp := pairingRate_pos hμ hρ hF0 hF1
  have hd := closedDenom_pos hμ hσ hF1
  unfold lifecyclePTwo freeSitePairProb transmissionProb infectedPairSeparationProb pTwo
  rw [pairingRate_eq_stationary hF0.ne' hstat]
  field_simp
  ring

/-- At the stationary free-site fraction, the law obtained from Figure 2 is exactly the Eq. (7)
offspring law. -/
theorem lifecycleOffspringLaw_eq (hμ : 0 < μ) (hσ : 0 < σ) (hβ : 0 < β) (hρ : 0 < ρ)
    (hF0 : 0 < F) (hF1 : F < 1) (hstat : ρ * F ^ 2 = σ * (1 - F)) :
    lifecycleOffspringLaw μ σ β ρ F = offspringLaw μ σ β F := by
  unfold lifecycleOffspringLaw offspringLaw
  rw [lifecyclePZero_eq hμ hσ hβ hρ hF0 hF1 hstat,
    lifecyclePOne_eq hμ hσ hβ hρ hF0 hF1 hstat,
    lifecyclePTwo_eq hμ hσ hβ hρ hF0 hF1 hstat]

private theorem pZero_pos (hμ : 0 < μ) (hσ : 0 < σ) (hβ : 0 < β)
    (hF0 : 0 < F) (hF1 : F < 1) : 0 < pZero μ σ β F := by
  have hd := closedDenom_pos hμ hσ hF1
  unfold pZero
  apply div_pos
  · apply mul_pos hμ
    nlinarith
  · positivity

private theorem pOne_pos (hμ : 0 < μ) (hσ : 0 < σ) (hβ : 0 < β)
    (hF1 : F < 1) : 0 < pOne μ σ β F := by
  have hd := closedDenom_pos hμ hσ hF1
  unfold pOne
  positivity

private theorem pTwo_pos (hμ : 0 < μ) (hσ : 0 < σ) (hβ : 0 < β)
    (hF1 : F < 1) : 0 < pTwo μ σ β F := by
  have hd := closedDenom_pos hμ hσ hF1
  unfold pTwo
  positivity

/-- The three Eq. (7) probabilities sum to one. -/
theorem probabilities_sum (hμ : 0 < μ) (hσ : 0 < σ) (hβ : 0 < β)
    (hF1 : F < 1) : pZero μ σ β F + pOne μ σ β F + pTwo μ σ β F = 1 := by
  have hd := closedDenom_pos hμ hσ hF1
  unfold pZero pOne pTwo
  field_simp
  ring

/-- The mass assigned by the Eq. (7) law to an arbitrary natural number. -/
theorem offspringLaw_singleton (k : ℕ) (hμ : 0 < μ) (hσ : 0 < σ) (hβ : 0 < β)
    (hF0 : 0 < F) (hF1 : F < 1) :
    (offspringLaw μ σ β F).real {k} =
      (if k = 0 then pZero μ σ β F else 0) +
      (if k = 1 then pOne μ σ β F else 0) +
      (if k = 2 then pTwo μ σ β F else 0) := by
  have h0 := (pZero_pos hμ hσ hβ hF0 hF1).le
  have h1 := (pOne_pos hμ hσ hβ hF1).le
  have h2 := (pTwo_pos hμ hσ hβ hF1).le
  simp only [offspringLaw, measureReal_def, add_apply, smul_apply,
    Measure.dirac_apply, smul_eq_mul]
  rcases Nat.lt_or_ge k 3 with hk | hk
  · interval_cases k <;> simp [h0, h1, h2]
  · have hne0 : k ≠ 0 := by omega
    have hne1 : k ≠ 1 := by omega
    have hne2 : k ≠ 2 := by omega
    simp [Set.indicator, hne0, hne1, hne2, Ne.symm hne0, Ne.symm hne1, Ne.symm hne2]

/-- The Eq. (7) offspring law is a probability measure. -/
theorem isProbabilityMeasure_offspringLaw (hμ : 0 < μ) (hσ : 0 < σ) (hβ : 0 < β)
    (hF0 : 0 < F) (hF1 : F < 1) : IsProbabilityMeasure (offspringLaw μ σ β F) := by
  have h0 := (pZero_pos hμ hσ hβ hF0 hF1).le
  have h1 := (pOne_pos hμ hσ hβ hF1).le
  have h2 := (pTwo_pos hμ hσ hβ hF1).le
  constructor
  simp only [offspringLaw, add_apply, smul_apply, measure_univ, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_add h0 h1, ← ENNReal.ofReal_add (by positivity) h2,
    probabilities_sum hμ hσ hβ hF1]
  simp

/-- The lifecycle-derived law is a probability measure. -/
theorem isProbabilityMeasure_lifecycleOffspringLaw (hμ : 0 < μ) (hσ : 0 < σ)
    (hβ : 0 < β) (hρ : 0 < ρ) (hF0 : 0 < F) (hF1 : F < 1) :
    IsProbabilityMeasure (lifecycleOffspringLaw μ σ β ρ F) := by
  have h := lifecycle_probabilities_nonneg hμ hσ hβ hρ hF0 hF1
  constructor
  simp only [lifecycleOffspringLaw, add_apply, smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h.1 h.2.1, ← ENNReal.ofReal_add (add_nonneg h.1 h.2.1) h.2.2,
    lifecycle_probabilities_sum hμ hσ hβ hρ hF0 hF1]
  simp

end Probabilities

section Branching

variable {μ σ β F : ℝ}

private theorem reproductionNumber_eq (hμ : 0 < μ) (hσ : 0 < σ) (hβ : 0 < β)
    (hF1 : F < 1) :
    reproductionNumber μ σ β F = pOne μ σ β F + 2 * pTwo μ σ β F := by
  have hd := closedDenom_pos hμ hσ hF1
  unfold reproductionNumber pOne pTwo
  field_simp
  ring

/-- The mean of the Eq. (7) offspring law is the Eq. (8) reproduction number. -/
theorem mean_offspringLaw (hμ : 0 < μ) (hσ : 0 < σ) (hβ : 0 < β) (hF1 : F < 1) :
    GaltonWatson.mean (offspringLaw μ σ β F) = ENNReal.ofReal (reproductionNumber μ σ β F) := by
  have h1 := (pOne_pos hμ hσ hβ hF1).le
  have h2 := (pTwo_pos hμ hσ hβ hF1).le
  change (∫⁻ k, (k : ENNReal) ∂offspringLaw μ σ β F) = _
  unfold offspringLaw
  rw [lintegral_add_measure, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac,
    lintegral_dirac, reproductionNumber_eq hμ hσ hβ hF1, ENNReal.ofReal_add h1 (by positivity),
    ENNReal.ofReal_mul (by norm_num)]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, smul_eq_mul, mul_zero, zero_add,
    mul_one, ENNReal.ofReal_ofNat]
  ring

/-- The probability-generating function of the Eq. (7) law is its quadratic polynomial. -/
theorem pgf_offspringLaw (hμ : 0 < μ) (hσ : 0 < σ) (hβ : 0 < β)
    (hF0 : 0 < F) (hF1 : F < 1) (s : ℝ) :
    pgf id (offspringLaw μ σ β F) s =
      pZero μ σ β F + pOne μ σ β F * s + pTwo μ σ β F * s ^ 2 := by
  have h0 := (pZero_pos hμ hσ hβ hF0 hF1).le
  have h1 := (pOne_pos hμ hσ hβ hF1).le
  have h2 := (pTwo_pos hμ hσ hβ hF1).le
  have i0 : Integrable (fun k : ℕ => s ^ id k)
      (ENNReal.ofReal (pZero μ σ β F) • Measure.dirac (0 : ℕ)) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have i1 : Integrable (fun k : ℕ => s ^ id k)
      (ENNReal.ofReal (pOne μ σ β F) • Measure.dirac (1 : ℕ)) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have i2 : Integrable (fun k : ℕ => s ^ id k)
      (ENNReal.ofReal (pTwo μ σ β F) • Measure.dirac (2 : ℕ)) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  change (∫ k, s ^ id k ∂offspringLaw μ σ β F) = _
  unfold offspringLaw
  rw [integral_add_measure (i0.add_measure i1) i2, integral_add_measure i0 i1,
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal h1,
    ENNReal.toReal_ofReal h2]
  simp only [id_eq, smul_eq_mul]
  ring

private theorem extinctionProbability_eq_min (hμ : 0 < μ) (hσ : 0 < σ) (hβ : 0 < β)
    (hF1 : F < 1) :
    extinctionProbability μ σ β F = min 1 (pZero μ σ β F / pTwo μ σ β F) := by
  have hd := closedDenom_pos hμ hσ hF1
  have h1F : 0 < 1 - F := by linarith
  unfold extinctionProbability pZero pTwo
  congr 1
  field_simp

private theorem isLeast_pgf (hμ : 0 < μ) (hσ : 0 < σ) (hβ : 0 < β)
    (hF0 : 0 < F) (hF1 : F < 1) :
    IsLeast {s : ℝ | s ∈ Icc 0 1 ∧ pgf id (offspringLaw μ σ β F) s = s}
      (extinctionProbability μ σ β F) := by
  have h0 := pZero_pos hμ hσ hβ hF0 hF1
  have h2 := pTwo_pos hμ hσ hβ hF1
  rw [extinctionProbability_eq_min hμ hσ hβ hF1]
  set p0 := pZero μ σ β F
  set p2 := pTwo μ σ β F
  have hr : 0 ≤ p0 / p2 := by positivity
  have key : ∀ s, pgf id (offspringLaw μ σ β F) s - s = (s - 1) * (p2 * s - p0) := by
    intro s
    rw [pgf_offspringLaw hμ hσ hβ hF0 hF1]
    have hsum := probabilities_sum (F := F) hμ hσ hβ hF1
    dsimp only [p0, p2]
    calc
      pZero μ σ β F + pOne μ σ β F * s + pTwo μ σ β F * s ^ 2 - s =
          (s - 1) * (pTwo μ σ β F * s - pZero μ σ β F) +
            s * (pZero μ σ β F + pOne μ σ β F + pTwo μ σ β F - 1) := by ring
      _ = (s - 1) * (pTwo μ σ β F * s - pZero μ σ β F) := by rw [hsum]; ring
  refine ⟨⟨⟨le_min zero_le_one hr, min_le_left _ _⟩, ?_⟩, ?_⟩
  · rcases le_total 1 (p0 / p2) with h | h
    · rw [min_eq_left h]
      linarith [key 1]
    · rw [min_eq_right h]
      have hroot : p2 * (p0 / p2) - p0 = 0 := by
        field_simp
        ring
      have hk := key (p0 / p2)
      rw [hroot, mul_zero] at hk
      linarith
  · rintro s ⟨⟨hs0, hs1⟩, hfix⟩
    have hk := key s
    rw [hfix, sub_self] at hk
    rcases mul_eq_zero.mp hk.symm with h | h
    · exact (min_le_left _ _).trans (by linarith)
    · have : s = p0 / p2 := by
        field_simp
        linarith
      exact (min_le_right _ _).trans this.ge

/-- The Galton--Watson extinction probability of the Eq. (7) offspring law is the unnumbered
fixed-point solution `q̂` displayed after Eq. (8). -/
theorem extinctionProb_offspringLaw (hμ : 0 < μ) (hσ : 0 < σ) (hβ : 0 < β)
    (hF0 : 0 < F) (hF1 : F < 1) :
    GaltonWatson.extinctionProb (offspringLaw μ σ β F) = extinctionProbability μ σ β F := by
  have h := @GaltonWatson.isLeast_extinctionProb (offspringLaw μ σ β F)
    (isProbabilityMeasure_offspringLaw hμ hσ hβ hF0 hF1)
  exact h.unique (isLeast_pgf hμ hσ hβ hF0 hF1)

/-- The display after Eq. (9): the free-site extinction expression in terms of the
individual-offspring reproduction number, obtained by eliminating `β` with Eq. (9). -/
theorem extinctionProbability_via_individual (hμ : 0 < μ) (hσ : 0 < σ) (hβ : 0 < β)
    (hF0 : 0 < F) (hF1 : F < 1) :
    extinctionProbability μ σ β F =
      min 1 (1 / individualReproductionNumber μ σ β F -
        μ * (individualReproductionNumber μ σ β F - 1) /
          (σ * individualReproductionNumber μ σ β F)) := by
  have h1F : 1 - F ≠ 0 := by linarith
  have h1F' : 0 < 1 - F := by linarith
  unfold extinctionProbability individualReproductionNumber
  congr 1
  field_simp
  ring

/-- Section 3.2: when the individual-offspring approximation is supercritical, its Eq. (5)
extinction probability exceeds the free-site value by the stated positive term. -/
theorem individualExtinctionProbability_comparison (hμ : 0 < μ) (hσ : 0 < σ)
    (hβ : 0 < β) (hF0 : 0 < F) (hF1 : F < 1)
    (hR : 1 < individualReproductionNumber μ σ β F) :
    individualExtinctionProbability μ σ (individualReproductionNumber μ σ β F) =
        extinctionProbability μ σ β F +
          μ ^ 2 * (individualReproductionNumber μ σ β F - 1) /
            (σ * (σ + μ) * individualReproductionNumber μ σ β F) ∧
      extinctionProbability μ σ β F <
        individualExtinctionProbability μ σ (individualReproductionNumber μ σ β F) := by
  rw [extinctionProbability_via_individual hμ hσ hβ hF0 hF1]
  set R := individualReproductionNumber μ σ β F
  have hR0 : 0 < R := by linarith
  have hlt : 1 / R - μ * (R - 1) / (σ * R) < 1 := by
    rw [div_sub_div _ _ hR0.ne' (by positivity), div_lt_one (by positivity)]
    nlinarith [mul_pos hμ (sub_pos.mpr hR), mul_pos (mul_pos hμ (sub_pos.mpr hR)) hR0]
  rw [min_eq_right hlt.le]
  have hpos : 0 < μ ^ 2 * (R - 1) / (σ * (σ + μ) * R) := by
    have := sub_pos.mpr hR
    positivity
  have heq : individualExtinctionProbability μ σ R =
      1 / R - μ * (R - 1) / (σ * R) + μ ^ 2 * (R - 1) / (σ * (σ + μ) * R) := by
    unfold individualExtinctionProbability
    field_simp
    ring
  exact ⟨heq, by linarith⟩

end Branching

section StationaryLifecycle

variable {μ σ β ρ F : ℝ}

/-- The mean of the lifecycle-derived offspring law is the Eq. (8) reproduction number. -/
theorem mean_lifecycleOffspringLaw (hμ : 0 < μ) (hσ : 0 < σ) (hβ : 0 < β)
    (hρ : 0 < ρ) (hF0 : 0 < F) (hF1 : F < 1)
    (hstat : ρ * F ^ 2 = σ * (1 - F)) :
    GaltonWatson.mean (lifecycleOffspringLaw μ σ β ρ F) =
      ENNReal.ofReal (reproductionNumber μ σ β F) := by
  rw [lifecycleOffspringLaw_eq hμ hσ hβ hρ hF0 hF1 hstat]
  exact mean_offspringLaw hμ hσ hβ hF1

/-- The Galton--Watson extinction probability of the lifecycle-derived offspring law is the
unnumbered fixed-point solution `q̂` displayed after Eq. (8). -/
theorem extinctionProb_lifecycleOffspringLaw (hμ : 0 < μ) (hσ : 0 < σ) (hβ : 0 < β)
    (hρ : 0 < ρ) (hF0 : 0 < F) (hF1 : F < 1)
    (hstat : ρ * F ^ 2 = σ * (1 - F)) :
    GaltonWatson.extinctionProb (lifecycleOffspringLaw μ σ β ρ F) =
      extinctionProbability μ σ β F := by
  rw [lifecycleOffspringLaw_eq hμ hσ hβ hρ hF0 hF1 hstat]
  exact extinctionProb_offspringLaw hμ hσ hβ hF0 hF1

end StationaryLifecycle

end Domains.Biology.Epidemiology.FreeBindingSiteOffspring
