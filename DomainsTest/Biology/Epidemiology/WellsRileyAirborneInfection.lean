/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.WellsRileyAirborneInfection

/-!
# Tests for the Wells–Riley equation

Non-vacuity witnesses with explicit numbers for every clause of `wells_riley`: three
susceptibles inhaling `Po(2)` counts, the unit dose and the expected case count at doses
two and one, and the ventilation bound on both sides of a target and with no infector.
-/

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.WellsRileyWanted

namespace DomainsTest.Biology.WellsRiley

/-! ### Counts: three susceptibles, each inhaling the count `ω` itself -/

-- Each of three susceptibles inhales the count `ω` itself.
private def counts : Fin 3 → ℕ → ℕ := fun _ => id

/-! ### Infection with dose `2`: `I = 2`, `q = 3`, `p = 1 / 2`, `t = 4`, `Q = 6` -/

-- The dose `I * q * p * t / Q` for those numbers is `2`.
private theorem dose_eq_two : inhaledDose 2 3 (1 / 2) 4 6 = 2 := by
  unfold inhaledDose
  norm_num

-- The Poisson mean for that dose, as a nonnegative real, is `2`.
private theorem rate_eq_two (h : 0 ≤ inhaledDose 2 3 (1 / 2) 4 6) :
    (⟨inhaledDose 2 3 (1 / 2) 4 6, h⟩ : NNReal) = 2 := by
  ext
  change inhaledDose 2 3 (1 / 2) 4 6 = ((2 : NNReal) : ℝ)
  rw [dose_eq_two]
  norm_num

-- Three susceptibles, each inhaling a `Po(2)` count: each is infected with probability
-- `1 - exp (-2)`.
example : ∀ i : Fin 3, (poissonMeasure 2) {ω | 1 ≤ counts i ω} =
    ENNReal.ofReal (infectionProb 2 3 (1 / 2) 4 6) := by
  have hlaw : ∀ i : Fin 3, HasLaw (counts i)
      (poissonMeasure ⟨inhaledDose 2 3 (1 / 2) 4 6,
        inhaledDose_nonneg 2 3 (1 / 2) 4 6 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)⟩) (poissonMeasure 2) := fun i => by
    rw [rate_eq_two _]
    exact HasLaw.id
  exact (wells_riley (poissonMeasure 2) 3 counts 2 3 (1 / 2) 4 6 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hlaw 0.5
    (Set.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩)).1

-- The expected number of new cases among them is `3 * (1 - exp (-2))`.
example : ∫ ω, ((Finset.univ.filter fun i => 1 ≤ counts i ω).card : ℝ)
    ∂(poissonMeasure 2) = 3 * (1 - Real.exp (-2)) := by
  have hlaw : ∀ i : Fin 3, HasLaw (counts i)
      (poissonMeasure ⟨inhaledDose 2 3 (1 / 2) 4 6,
        inhaledDose_nonneg 2 3 (1 / 2) 4 6 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)⟩) (poissonMeasure 2) := fun i => by
    rw [rate_eq_two _]
    exact HasLaw.id
  have hP : infectionProb 2 3 (1 / 2) 4 6 = 1 - Real.exp (-2) := by
    unfold infectionProb
    rw [dose_eq_two]
  have h3 := (wells_riley (poissonMeasure 2) 3 counts 2 3 (1 / 2) 4 6 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlaw 0.5
    (Set.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩)).2.2.1
  rw [hP] at h3
  simpa using h3

/-! ### The quantum -/

-- With `I = q = p = t = Q = 1` the dose is `1`.
private theorem dose_eq_one : inhaledDose 1 1 1 1 1 = 1 := by
  unfold inhaledDose
  norm_num

-- The Poisson mean for that dose, as a nonnegative real, is `1`.
private theorem rate_eq_one (h : 0 ≤ inhaledDose 1 1 1 1 1) :
    (⟨inhaledDose 1 1 1 1 1, h⟩ : NNReal) = 1 := by
  ext
  change inhaledDose 1 1 1 1 1 = ((1 : NNReal) : ℝ)
  rw [dose_eq_one]
  norm_num

-- One quantum on average infects with probability `1 - exp (-1)`.
example : infectionProb 1 1 1 1 1 = 1 - Real.exp (-1) := by
  have hlaw : ∀ i : Fin 3, HasLaw (counts i)
      (poissonMeasure ⟨inhaledDose 1 1 1 1 1,
        inhaledDose_nonneg 1 1 1 1 1 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)⟩) (poissonMeasure 1) := fun i => by
    rw [rate_eq_one _]
    exact HasLaw.id
  exact (wells_riley (poissonMeasure 1) 3 counts 1 1 1 1 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hlaw 0.5
    (Set.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩)).2.1 dose_eq_one

-- At unit dose the expected number of new cases among three susceptibles is
-- `3 * (1 - exp (-1))`.
example : ∫ ω, ((Finset.univ.filter fun i => 1 ≤ counts i ω).card : ℝ)
    ∂(poissonMeasure 1) = 3 * (1 - Real.exp (-1)) := by
  have hlaw : ∀ i : Fin 3, HasLaw (counts i)
      (poissonMeasure ⟨inhaledDose 1 1 1 1 1,
        inhaledDose_nonneg 1 1 1 1 1 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)⟩) (poissonMeasure 1) := fun i => by
    rw [rate_eq_one _]
    exact HasLaw.id
  have hP : infectionProb 1 1 1 1 1 = 1 - Real.exp (-1) := by
    unfold infectionProb
    rw [dose_eq_one]
  have h3 := (wells_riley (poissonMeasure 1) 3 counts 1 1 1 1 1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlaw 0.5
    (Set.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩)).2.2.1
  rw [hP] at h3
  simpa using h3

/-! ### Ventilation -/

-- With `Q = 12` the dose `2 * 3 * (1 / 2) * 4 / 12` is `1`.
private theorem dose_twelve_eq_one : inhaledDose 2 3 (1 / 2) 4 12 = 1 := by
  unfold inhaledDose
  norm_num

-- The Poisson mean for that dose, as a nonnegative real, is `1`.
private theorem rate_twelve_eq_one (h : 0 ≤ inhaledDose 2 3 (1 / 2) 4 12) :
    (⟨inhaledDose 2 3 (1 / 2) 4 12, h⟩ : NNReal) = 1 := by
  ext
  change inhaledDose 2 3 (1 / 2) 4 12 = ((1 : NNReal) : ℝ)
  rw [dose_twelve_eq_one]
  norm_num

-- With `I * q * p * t = 12` and the target `P* = 1 - exp (-1)`, the bound is `Q ≥ 12`:
-- `Q = 12` meets the target and `Q = 6` does not.
example :
    infectionProb 2 3 (1 / 2) 4 12 ≤ 1 - Real.exp (-1) ∧
      ¬ infectionProb 2 3 (1 / 2) 4 6 ≤ 1 - Real.exp (-1) := by
  have hP0 : 0 < 1 - Real.exp (-1) := by
    have h := Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num)
    linarith
  have hP1 : 1 - Real.exp (-1) < 1 := by linarith [Real.exp_pos (-1)]
  have hL : -Real.log (1 - (1 - Real.exp (-1))) = 1 := by
    rw [sub_sub_cancel, Real.log_exp, neg_neg]
  have hlaw12 : ∀ i : Fin 3, HasLaw (counts i)
      (poissonMeasure ⟨inhaledDose 2 3 (1 / 2) 4 12,
        inhaledDose_nonneg 2 3 (1 / 2) 4 12 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)⟩) (poissonMeasure 1) := fun i => by
    rw [rate_twelve_eq_one _]
    exact HasLaw.id
  have hlaw6 : ∀ i : Fin 3, HasLaw (counts i)
      (poissonMeasure ⟨inhaledDose 2 3 (1 / 2) 4 6,
        inhaledDose_nonneg 2 3 (1 / 2) 4 6 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)⟩) (poissonMeasure 2) := fun i => by
    rw [rate_eq_two _]
    exact HasLaw.id
  have h12 := (wells_riley (poissonMeasure 1) 3 counts 2 3 (1 / 2) 4 12 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlaw12 (1 - Real.exp (-1))
    (Set.mem_Ioo.mpr ⟨hP0, hP1⟩)).2.2.2
  have h6 := (wells_riley (poissonMeasure 2) 3 counts 2 3 (1 / 2) 4 6 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlaw6 (1 - Real.exp (-1))
    (Set.mem_Ioo.mpr ⟨hP0, hP1⟩)).2.2.2
  refine ⟨h12.2 ?_, fun h => ?_⟩
  · unfold requiredVentilation
    rw [hL]
    norm_num
  · have hle := h6.1 h
    unfold requiredVentilation at hle
    rw [hL] at hle
    norm_num at hle

-- With no infector the dose is `0`, whatever the ventilation rate.
private theorem dose_eq_zero (Q : ℝ) : inhaledDose 0 3 1 1 Q = 0 := by
  unfold inhaledDose
  simp

-- The Poisson mean for that dose, as a nonnegative real, is `0`.
private theorem rate_eq_zero (Q : ℝ) (h : 0 ≤ inhaledDose 0 3 1 1 Q) :
    (⟨inhaledDose 0 3 1 1 Q, h⟩ : NNReal) = 0 := by
  ext
  change inhaledDose 0 3 1 1 Q = ((0 : NNReal) : ℝ)
  rw [dose_eq_zero]
  norm_num

-- With no infector the bound is `Q ≥ 0`: every ventilation rate meets every target.
example (Q Pstar : ℝ) (hQ : 0 < Q) (hP0 : 0 < Pstar) (hP1 : Pstar < 1) :
    infectionProb 0 3 1 1 Q ≤ Pstar := by
  have hlaw : ∀ i : Fin 3, HasLaw (counts i)
      (poissonMeasure ⟨inhaledDose 0 3 1 1 Q,
        inhaledDose_nonneg 0 3 1 1 Q hQ le_rfl (by norm_num) (by norm_num)
          (by norm_num)⟩) (poissonMeasure 0) := fun i => by
    rw [rate_eq_zero _ _]
    exact HasLaw.id
  have h := (wells_riley (poissonMeasure 0) 3 counts 0 3 1 1 Q hQ le_rfl (by norm_num)
    (by norm_num) (by norm_num) hlaw Pstar (Set.mem_Ioo.mpr ⟨hP0, hP1⟩)).2.2.2
  apply h.2
  unfold requiredVentilation
  simp only [zero_mul, zero_div]
  exact hQ.le

end DomainsTest.Biology.WellsRiley
