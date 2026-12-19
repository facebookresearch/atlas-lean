/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.PosteriorThermalSuitabilityWindow

/-! Tests for the posterior thermal suitability window.

* One-draw posterior (a point mass on the curve that is positive exactly on `[0, 1]`): the
  posterior probability is `1` on `[0, 1]` and `0` elsewhere; the suitability set is `[0, 1]`
  for every `α ∈ (0, 1]`, all of `ℝ` for `α ≤ 0` and empty for `α > 1` (the lemmas
  `suitabilitySet_eq_univ_of_nonpos` and `suitabilitySet_eq_empty_of_one_lt`, also checked at a
  negative level and, for the two-draw posterior below, at `α = 3/2`); the interval theorems
  apply and the exposure counts the months with mean temperature in `[0, 1]`.
* Two equally weighted draws, positive on the disjoint intervals `[0, 1]` and `[2, 3]`: the
  posterior probability is `1/2` on both, and `𝒯_{1/2}` contains `1` and `2` but not `3/2`, so
  it is not an interval and the posterior probability curve is not quasi-concave.
* Trait draws: with all traits positive the posterior probability of `R₀ > 0` is `1`; with
  `b = 0` it is `0`. -/

namespace DomainsTest.Biology.Epidemiology.PosteriorThermalSuitabilityWindow

open MeasureTheory Set
open Domains.Biology.Epidemiology.PosteriorThermalSuitabilityWindow
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix
open WantedExt.Biology.TemperatureDependentReproductionNumberWanted

/-! ### One-draw posterior -/

/-- The single draw: positive exactly on `[0, 1]`. -/
noncomputable def R1 : ℝ → Unit → ℝ := fun T _ => if T ∈ Icc (0 : ℝ) 1 then 1 else 0

/-- The posterior is a point mass. -/
noncomputable abbrev P1 : Measure Unit := Measure.dirac ()

instance : IsProbabilityMeasure P1 := ⟨Measure.dirac_apply_of_mem (mem_univ ())⟩

theorem prob1 (T : ℝ) : posteriorPositiveProb P1 R1 T = (Icc (0 : ℝ) 1).indicator 1 T := by
  unfold posteriorPositiveProb R1
  by_cases h : T ∈ Icc (0 : ℝ) 1
  · simp [h]
  · simp [h]

theorem suit1 {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) : suitabilitySet P1 R1 α = Icc 0 1 := by
  ext T
  simp only [suitabilitySet, mem_ofPred_eq, prob1]
  by_cases h : T ∈ Icc (0 : ℝ) 1
  · simp [h, h1]
  · simp [h, not_le.mpr h0]

/-- The interior case of the threshold: `𝒯_α = [0, 1]` for `α = 1/2`. -/
example : suitabilitySet P1 R1 (1 / 2) = Icc 0 1 := suit1 (by norm_num) (by norm_num)

/-- `α ≤ 0` gives every temperature, at `α = 0` and at a negative level. -/
example : suitabilitySet P1 R1 0 = univ := suitabilitySet_eq_univ_of_nonpos P1 R1 le_rfl

example : suitabilitySet P1 R1 (-1 / 2) = univ :=
  suitabilitySet_eq_univ_of_nonpos P1 R1 (by norm_num)

/-- `α > 1` gives no temperature for the probability measure `P1`. -/
example : suitabilitySet P1 R1 2 = ∅ := suitabilitySet_eq_empty_of_one_lt P1 R1 (by norm_num)

/-- Nestedness on the instance: `𝒯_1 ⊆ 𝒯_{1/2}`. -/
example : suitabilitySet P1 R1 1 ⊆ suitabilitySet P1 R1 (1 / 2) :=
  suitabilitySet_antitone P1 R1 (by norm_num)

/-- The posterior probability is unimodal with mode `0`. -/
theorem unimodal1 : MonotoneOn (posteriorPositiveProb P1 R1) (Iic 0) ∧
    AntitoneOn (posteriorPositiveProb P1 R1) (Ici 0) := by
  constructor
  · intro x hx y hy hxy
    simp only [prob1, mem_Iic] at *
    by_cases hy0 : y ∈ Icc (0 : ℝ) 1
    · have : y = 0 := le_antisymm hy hy0.1
      subst this
      simp only [Set.indicator, hy0, ite_true, Pi.one_apply]
      split_ifs <;> norm_num
    · simp only [Set.indicator, hy0, ite_false]
      have hx0 : x ∉ Icc (0 : ℝ) 1 := fun hx0 => hy0 ⟨hx0.1.trans hxy, by
        have := hy; exact absurd (hx0.2) (by intro; exact hy0 ⟨by linarith [hx0.1], by linarith⟩)⟩
      simp [hx0]
  · intro x hx y hy hxy
    simp only [prob1, mem_Ici] at *
    by_cases hx1 : x ≤ 1
    · by_cases hy1 : y ≤ 1
      · have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx, hx1⟩
        have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hy, hy1⟩
        simp [hx', hy']
      · have hy' : y ∉ Icc (0 : ℝ) 1 := fun h => hy1 h.2
        simp [hy']
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
    · have hx' : x ∉ Icc (0 : ℝ) 1 := fun h => hx1 h.2
      have hy' : y ∉ Icc (0 : ℝ) 1 := fun h => hx1 (hxy.trans h.2)
      simp [hx', hy']

/-- The interval theorem for a unimodal posterior curve applies. -/
example (α : ℝ) : (suitabilitySet P1 R1 α).OrdConnected :=
  ordConnected_suitabilitySet_of_unimodal P1 R1 0 unimodal1.1 unimodal1.2 α

/-- Months with mean temperature `0` and `1` are suitable; the others are not. -/
example : exposure (suitabilitySet P1 R1 (1 / 2)) (fun m : Fin 12 => (m : ℝ)) = 2 := by
  rw [suit1 (by norm_num) (by norm_num)]
  classical
  unfold exposure
  have : (Finset.univ.filter fun m : Fin 12 => ((m : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1)
      = {0, 1} := by
    ext m
    fin_cases m <;> norm_num
  beta_reduce
  convert (congrArg Finset.card this).trans (by decide : ({0, 1} : Finset (Fin 12)).card = 2)

/-- Exposure for `α ≤ 0` is all twelve months, and for `α > 1` it is `0`. -/
example : exposure (suitabilitySet P1 R1 0) (fun m : Fin 12 => (m : ℝ)) = 12 := by
  classical
  rw [suitabilitySet_eq_univ_of_nonpos P1 R1 le_rfl]
  unfold exposure
  simp

example : exposure (suitabilitySet P1 R1 2) (fun m : Fin 12 => (m : ℝ)) = 0 := by
  classical
  rw [suitabilitySet_eq_empty_of_one_lt P1 R1 (by norm_num)]
  unfold exposure
  simp

/-! ### Closed interval for the one-draw posterior -/

theorem quasiconcave1 : QuasiconcaveOn ℝ univ (posteriorPositiveProb P1 R1) := by
  intro r
  have key : {x | x ∈ (univ : Set ℝ) ∧ r ≤ posteriorPositiveProb P1 R1 x}
      = if r ≤ 0 then univ else if r ≤ 1 then Icc 0 1 else ∅ := by
    ext T
    simp only [mem_univ, true_and, mem_ofPred_eq, prob1]
    by_cases h0 : r ≤ 0
    · have h1 : r ≤ 1 := by linarith
      by_cases h : T ∈ Icc (0 : ℝ) 1 <;> simp [h, h0, h1]
    · by_cases h1 : r ≤ 1 <;> by_cases h : T ∈ Icc (0 : ℝ) 1 <;> simp [h, h0, h1]
  rw [key]
  split_ifs
  · exact convex_univ
  · exact convex_Icc 0 1
  · exact convex_empty

theorem usc1 : UpperSemicontinuous (posteriorPositiveProb P1 R1) := by
  have : posteriorPositiveProb P1 R1 = (Icc (0 : ℝ) 1).indicator 1 := funext prob1
  rw [this]
  exact isClosed_Icc.upperSemicontinuous_indicator zero_le_one

/-- The closed-interval theorem applies and recovers the endpoints `0` and `1`. -/
example : suitabilitySet P1 R1 (1 / 2) = Icc (sInf (suitabilitySet P1 R1 (1 / 2)))
    (sSup (suitabilitySet P1 R1 (1 / 2))) := by
  have h : suitabilitySet P1 R1 (1 / 2) = Icc 0 1 := suit1 (by norm_num) (by norm_num)
  exact suitabilitySet_eq_Icc P1 R1 quasiconcave1 usc1 (1 / 2)
    (by rw [h]; exact nonempty_Icc.mpr zero_le_one) (by rw [h]; exact bddBelow_Icc)
    (by rw [h]; exact bddAbove_Icc)

example : sInf (suitabilitySet P1 R1 (1 / 2)) = 0 ∧ sSup (suitabilitySet P1 R1 (1 / 2)) = 1 := by
  rw [suit1 (by norm_num) (by norm_num)]
  exact ⟨csInf_Icc zero_le_one, csSup_Icc zero_le_one⟩

/-! ### Two equally weighted draws with disjoint positivity intervals -/

/-- Draw `true` is positive exactly on `[0, 1]`, draw `false` exactly on `[2, 3]`. -/
noncomputable def R2 : ℝ → Bool → ℝ := fun T b =>
  if b = true then (if T ∈ Icc (0 : ℝ) 1 then 1 else 0)
  else (if T ∈ Icc (2 : ℝ) 3 then 1 else 0)

/-- The posterior: each draw has probability `1/2`. -/
noncomputable abbrev P2 : Measure Bool :=
  (2 : ENNReal)⁻¹ • (Measure.dirac true + Measure.dirac false)

instance P2_prob : IsProbabilityMeasure P2 :=
  ⟨by simp [← two_mul, ENNReal.mul_inv_cancel]⟩

theorem P2_single (b : Bool) : P2.real {b} = 1 / 2 := by
  rw [measureReal_def]
  cases b <;> simp [Measure.dirac_apply' _ (MeasurableSet.singleton _)]

theorem prob2_left {T : ℝ} (h : T ∈ Icc (0 : ℝ) 1) : posteriorPositiveProb P2 R2 T = 1 / 2 := by
  have h2 : T ∉ Icc (2 : ℝ) 3 := fun h' => by linarith [h.2, h'.1]
  have : {ω : Bool | 0 < R2 T ω} = {true} := by
    ext b
    cases b <;> simp [R2, h, h2]
  rw [posteriorPositiveProb, this, P2_single]

theorem prob2_right {T : ℝ} (h : T ∈ Icc (2 : ℝ) 3) : posteriorPositiveProb P2 R2 T = 1 / 2 := by
  have h2 : T ∉ Icc (0 : ℝ) 1 := fun h' => by linarith [h'.2, h.1]
  have : {ω : Bool | 0 < R2 T ω} = {false} := by
    ext b
    cases b <;> simp [R2, h, h2]
  rw [posteriorPositiveProb, this, P2_single]

/-- At level `1/2` the suitability set contains both intervals. -/
theorem suit2_half : suitabilitySet P2 R2 (1 / 2) ⊇ Icc 0 1 ∪ Icc 2 3 := by
  rintro T (h | h)
  · exact (prob2_left h).ge
  · exact (prob2_right h).ge

/-- It is not an interval: `1` and `2` are suitable but `3/2` is not. -/
theorem not_ordConnected2 : ¬ (suitabilitySet P2 R2 (1 / 2)).OrdConnected := by
  intro h
  have h1 : (1 : ℝ) ∈ suitabilitySet P2 R2 (1 / 2) := suit2_half (Or.inl ⟨by norm_num, le_rfl⟩)
  have h2 : (2 : ℝ) ∈ suitabilitySet P2 R2 (1 / 2) := suit2_half (Or.inr ⟨le_rfl, by norm_num⟩)
  have h3 : (3 / 2 : ℝ) ∈ suitabilitySet P2 R2 (1 / 2) :=
    h.out h1 h2 ⟨by norm_num, by norm_num⟩
  have hz : posteriorPositiveProb P2 R2 (3 / 2) = 0 := by
    have : {ω : Bool | 0 < R2 (3 / 2) ω} = ∅ := by
      ext b
      cases b <;> simp [R2] <;> norm_num
    rw [posteriorPositiveProb, this]
    simp
  have : (1 / 2 : ℝ) ≤ posteriorPositiveProb P2 R2 (3 / 2) := h3
  rw [hz] at this
  norm_num at this

/-- At a level above `1` the two-draw posterior, a probability measure, has no suitable
temperature. -/
example : suitabilitySet P2 R2 (3 / 2) = ∅ := by
  exact suitabilitySet_eq_empty_of_one_lt P2 R2 (by norm_num)

/-- Hence the posterior probability curve is not quasi-concave, so the unimodality of each
draw does not give an interval. -/
example : ¬ QuasiconcaveOn ℝ univ (posteriorPositiveProb P2 R2) := fun hq =>
  not_ordConnected2 (ordConnected_suitabilitySet P2 R2 hq (1 / 2))

/-! ### Trait draws -/

/-- With every trait positive in every draw the posterior probability of `R₀ > 0` is `1`. -/
example : posteriorPositiveProb (Measure.dirac ())
    (fun _ (_ : Unit) => R0 (infectionMatrix 2 3 1 1 2 4 (1 / 2) 1 10)
      (removalMatrix 1 1)) 0 = 1 := by
  have h := posteriorPositiveProb_traits (Measure.dirac ())
    (fun _ _ => 2) (fun _ _ => 3) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 2)
    (fun _ _ => 4) (fun _ _ => 1 / 2) (fun _ _ => 1) 10 1 (by norm_num) (by norm_num) 0
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => ⟨by norm_num, by norm_num⟩) (fun _ => by norm_num)
  rw [h]
  have : {ω : Unit | 0 < (2 : ℝ) ∧ 0 < (3 : ℝ) ∧ 0 < (1 : ℝ) ∧ 0 < (4 : ℝ) ∧ 0 < (1 / 2 : ℝ) ∧
      0 < (1 : ℝ)} = univ := by
    ext; simp
  simp

/-- With the trait `b` identically `0` the posterior probability of `R₀ > 0` is `0`. -/
example : posteriorPositiveProb (Measure.dirac ())
    (fun _ (_ : Unit) => R0 (infectionMatrix 2 0 1 1 2 4 (1 / 2) 1 10)
      (removalMatrix 1 1)) 0 = 0 := by
  have h := posteriorPositiveProb_traits (Measure.dirac ())
    (fun _ _ => 2) (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 2)
    (fun _ _ => 4) (fun _ _ => 1 / 2) (fun _ _ => 1) 10 1 (by norm_num) (by norm_num) 0
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => ⟨by norm_num, by norm_num⟩) (fun _ => by norm_num)
  rw [h]
  simp

end DomainsTest.Biology.Epidemiology.PosteriorThermalSuitabilityWindow
