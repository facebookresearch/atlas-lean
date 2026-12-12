/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.TestingTemporalMonotonicity
import MathlibExt.Probability.Statistics.ProbabilityRaising
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Tests for testing and temporal monotonicity bounds

A Dirac population concentrated on one infected, tested person, over two dates: at the
earlier date no test is positive, at the later date every test is positive. The per-date
population interval is nontrivial at the earlier date and collapses to a point at the later
date. Temporal refinement is exercised on both sides: an earlier higher lower bound and a
later lower upper bound each strictly narrow the interval, and attained extrema compute the
refined endpoints.

A uniform population on four people, with positive untested mass and a nontrivial
tested-negative stratum at both dates: the per-date population intervals are checked
against hand-computed endpoints, and the complement identity for the positivity rate is
checked against hand-computed values.
-/

namespace DomainsTest.Biology.Epidemiology.TestingTemporalMonotonicity

open MeasureTheory ProbabilityTheory Set
open Domains.Biology.Epidemiology.TestingTemporalMonotonicity
open WantedExt.Biology.TestingTemporalMonotonicityWanted

-- A Dirac population on the one infected and tested person.
private noncomputable def μ : Measure Bool := Measure.dirac true

private instance : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure

private def C : Bool → Set Bool := fun _ => {true}

private def T : Bool → Set Bool := fun _ => {true}

-- No positive test at the earlier date, a positive test at the later date.
private def R : Bool → Set Bool := fun d => match d with | false => ∅ | true => {true}

private def L₁₀ : Bool → ℝ := fun _ => 0

private def U₁₀ : Bool → ℝ := fun _ => 1

private lemma hC : ∀ d, MeasurableSet (C d) := fun _ => MeasurableSet.of_discrete

private lemma hT : ∀ d, MeasurableSet (T d) := fun _ => MeasurableSet.of_discrete

private lemma hR : ∀ d, MeasurableSet (R d) := fun _ => MeasurableSet.of_discrete

private lemma hRT : ∀ d, R d ⊆ T d := by
  intro d
  cases d
  · change (∅ : Set Bool) ⊆ {true}
    exact Set.empty_subset _
  · change ({true} : Set Bool) ⊆ {true}
    exact Subset.rfl

private lemma hspec : ∀ d, μ.real (R d \ C d) = 0 := by
  intro d
  cases d
  · have e : R false \ C false = (∅ : Set Bool) := by
      change ((∅ : Set Bool) \ {true}) = ∅
      simp
    rw [e]
    exact measureReal_empty
  · have e : R true \ C true = (∅ : Set Bool) := by
      change (({true} : Set Bool) \ {true}) = ∅
      simp
    rw [e]
    exact measureReal_empty

private lemma h10 : ∀ d, μ[|T d ∩ (R d)ᶜ].real (C d) ∈ Icc (L₁₀ d) (U₁₀ d) := by
  intro d
  cases d
  · have e : T false ∩ (R false)ᶜ = ({true} : Set Bool) := by
      change (({true} : Set Bool) ∩ (∅ : Set Bool)ᶜ) = {true}
      simp
    have h1 : μ.real ({true} : Set Bool) = 1 := Measure.dirac_real_apply_of_mem rfl
    have hcap : ({true} : Set Bool) ∩ C false = {true} := by
      change (({true} : Set Bool) ∩ {true}) = {true}
      simp
    rw [ProbabilityRaising.condReal_apply MeasurableSet.of_discrete, e, hcap, h1,
      div_one]
    exact ⟨zero_le_one, le_rfl⟩
  · have e : T true ∩ (R true)ᶜ = (∅ : Set Bool) := by
      change (({true} : Set Bool) ∩ ({true} : Set Bool)ᶜ) = ∅
      simp
    have h0 : μ.real (∅ : Set Bool) = 0 := measureReal_empty
    have ecap : (∅ : Set Bool) ∩ C true = ∅ := Set.empty_inter _
    rw [ProbabilityRaising.condReal_apply MeasurableSet.of_discrete, e, ecap, h0,
      div_zero]
    exact ⟨le_rfl, zero_le_one⟩

private lemma htest : ∀ d, μ[|(T d)ᶜ].real (C d) ≤ μ[|T d].real (C d) := by
  intro d
  have e0 : μ[|(T d)ᶜ].real (C d) = 0 := by
    have e : (T d)ᶜ = ({true}ᶜ : Set Bool) := rfl
    have h0 : μ.real ({true}ᶜ : Set Bool) = 0 := by
      change (Measure.dirac true).real ({true}ᶜ : Set Bool) = 0
      rw [Measure.dirac_real_apply]
      exact Set.indicator_of_notMem (by decide : true ∉ ({true}ᶜ : Set Bool)) _
    rw [ProbabilityRaising.condReal_apply MeasurableSet.of_discrete, e, h0, div_zero]
  have e1 : μ[|T d].real (C d) = 1 := by
    have eT : T d = ({true} : Set Bool) := rfl
    have h1 : μ.real ({true} : Set Bool) = 1 := Measure.dirac_real_apply_of_mem rfl
    have hcap : ({true} : Set Bool) ∩ C d = {true} := by
      change (({true} : Set Bool) ∩ {true}) = {true}
      simp
    rw [ProbabilityRaising.condReal_apply MeasurableSet.of_discrete, eT, hcap, h1,
      div_one]
  rw [e0, e1]
  exact zero_le_one

private lemma hcumul : ∀ d' d, d' ≤ d → C d' ⊆ C d := by
  intro d' d _
  change ({true} : Set Bool) ⊆ {true}
  exact Subset.rfl

private theorem hmain :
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
    (∀ (bLower bUpper : Bool → ℝ),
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
        refinedLower = l ∧ refinedUpper = u ∧ μ.real (C d) ∈ Icc l u)) :=
  infectionRate_bounds_testing_temporalMonotonicity
    μ C T R L₁₀ U₁₀ hC hT hR hRT hspec h10 htest hcumul

private lemma hper (d : Bool) :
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
        (μ[|T d].real (R d) + U₁₀ d * (1 - μ[|T d].real (R d))) * μ.real ((T d)ᶜ)) :=
  hmain.1 d

private lemma hmono : Monotone (fun d => μ.real (C d)) := hmain.2.1

-- At the later date every test is positive, so the population interval collapses to a point.
example : μ.real (C true) ∈ Icc (1 : ℝ) 1 := by
  have h6 : μ.real (C true) ∈ Icc
      (μ.real (R true) + L₁₀ true * (1 - μ[|T true].real (R true)) * μ.real (T true))
      (μ.real (R true) + U₁₀ true * (1 - μ[|T true].real (R true)) * μ.real (T true) +
        (μ[|T true].real (R true) + U₁₀ true * (1 - μ[|T true].real (R true))) *
          μ.real ((T true)ᶜ)) := (hper true).2.2.2.2.2
  have hR1 : μ.real (R true) = 1 := by
    have e : R true = ({true} : Set Bool) := rfl
    rw [e]
    exact Measure.dirac_real_apply_of_mem rfl
  have hπ1 : μ[|T true].real (R true) = 1 := by
    have eT : T true = ({true} : Set Bool) := rfl
    have eR : R true = ({true} : Set Bool) := rfl
    have h1 : μ.real ({true} : Set Bool) = 1 := Measure.dirac_real_apply_of_mem rfl
    rw [ProbabilityRaising.condReal_apply MeasurableSet.of_discrete, eT, eR,
      Set.inter_self, h1, div_one]
  have hT1 : μ.real (T true) = 1 := by
    have eT : T true = ({true} : Set Bool) := rfl
    rw [eT]
    exact Measure.dirac_real_apply_of_mem rfl
  have hTc1 : μ.real ((T true)ᶜ) = 0 := by
    have eT : T true = ({true} : Set Bool) := rfl
    rw [eT]
    change (Measure.dirac true).real ({true}ᶜ : Set Bool) = 0
    rw [Measure.dirac_real_apply]
    exact Set.indicator_of_notMem (by decide : true ∉ ({true}ᶜ : Set Bool)) _
  rw [hR1, hπ1, hT1, hTc1] at h6
  simp only [L₁₀, U₁₀, sub_self, mul_zero, mul_one, add_zero] at h6
  exact h6

-- At the earlier date no test is positive, so the lower bound is zero and the upper is one.
example : μ.real (C false) ∈ Icc (0 : ℝ) 1 := by
  have h6 : μ.real (C false) ∈ Icc
      (μ.real (R false) +
        L₁₀ false * (1 - μ[|T false].real (R false)) * μ.real (T false))
      (μ.real (R false) +
        U₁₀ false * (1 - μ[|T false].real (R false)) * μ.real (T false) +
        (μ[|T false].real (R false) + U₁₀ false * (1 - μ[|T false].real (R false))) *
          μ.real ((T false)ᶜ)) := (hper false).2.2.2.2.2
  have hR0 : μ.real (R false) = 0 := by
    have e : R false = (∅ : Set Bool) := rfl
    rw [e]
    exact measureReal_empty
  have hπ0 : μ[|T false].real (R false) = 0 := by
    have eT : T false = ({true} : Set Bool) := rfl
    have eR : R false = (∅ : Set Bool) := rfl
    have h0 : μ.real (∅ : Set Bool) = 0 := measureReal_empty
    rw [ProbabilityRaising.condReal_apply MeasurableSet.of_discrete, eT, eR,
      Set.inter_empty, h0, zero_div]
  have hT0 : μ.real (T false) = 1 := by
    have eT : T false = ({true} : Set Bool) := rfl
    rw [eT]
    exact Measure.dirac_real_apply_of_mem rfl
  have hTc0 : μ.real ((T false)ᶜ) = 0 := by
    have eT : T false = ({true} : Set Bool) := rfl
    rw [eT]
    change (Measure.dirac true).real ({true}ᶜ : Set Bool) = 0
    rw [Measure.dirac_real_apply]
    exact Set.indicator_of_notMem (by decide : true ∉ ({true}ᶜ : Set Bool)) _
  rw [hR0, hπ0, hT0, hTc0] at h6
  simp only [L₁₀, U₁₀, sub_zero, mul_zero, mul_one, add_zero, zero_add] at h6
  exact h6

-- The infection rate is nondecreasing across the two dates.
example : μ.real (C false) ≤ μ.real (C true) := hmono (by decide)

-- Bounds whose earlier lower bound exceeds the later one.
private def bLowerA : Bool → ℝ := fun d => match d with | false => 1 | true => 0

private def bUpperA : Bool → ℝ := fun _ => 1

-- Bounds whose later upper bound falls below the earlier one.
private def bLowerB : Bool → ℝ := fun _ => 1

private def bUpperB : Bool → ℝ := fun d => match d with | false => 2 | true => 1

-- An earlier higher lower bound strictly narrows the refined interval from below.
example : sInf (bUpperA '' Ici true) - sSup (bLowerA '' Iic true) <
    bUpperA true - bLowerA true := by
  have hbA : ∀ d, μ.real (C d) ∈ Icc (bLowerA d) (bUpperA d) := by
    intro d
    have h1 : μ.real (C d) = 1 := Measure.dirac_real_apply_of_mem rfl
    rw [h1]
    cases d
    · exact ⟨le_rfl, le_rfl⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hiff : (sInf (bUpperA '' Ici true) - sSup (bLowerA '' Iic true) <
      bUpperA true - bLowerA true) ↔
      ((∃ d' < true, bLowerA true < bLowerA d') ∨
        (∃ d' > true, bUpperA d' < bUpperA true)) :=
    (hmain.2.2 bLowerA bUpperA hbA true).2.2.2.2.2.2.2.2.1
  rw [hiff]
  refine Or.inl ⟨false, by decide, ?_⟩
  change (0 : ℝ) < 1
  exact zero_lt_one

-- A later lower upper bound strictly narrows the refined interval from above.
example : sInf (bUpperB '' Ici false) - sSup (bLowerB '' Iic false) <
    bUpperB false - bLowerB false := by
  have hbB : ∀ d, μ.real (C d) ∈ Icc (bLowerB d) (bUpperB d) := by
    intro d
    have h1 : μ.real (C d) = 1 := Measure.dirac_real_apply_of_mem rfl
    rw [h1]
    cases d
    · exact ⟨le_rfl, one_le_two⟩
    · exact ⟨le_rfl, le_rfl⟩
  have hiff : (sInf (bUpperB '' Ici false) - sSup (bLowerB '' Iic false) <
      bUpperB false - bLowerB false) ↔
      ((∃ d' < false, bLowerB false < bLowerB d') ∨
        (∃ d' > false, bUpperB d' < bUpperB false)) :=
    (hmain.2.2 bLowerB bUpperB hbB false).2.2.2.2.2.2.2.2.1
  rw [hiff]
  refine Or.inr ⟨true, by decide, ?_⟩
  change (1 : ℝ) < 2
  exact one_lt_two

example : Icc (sSup (bLowerA '' Iic true)) (sInf (bUpperA '' Ici true)) ⊂
    Icc (bLowerA true) (bUpperA true) := by
  have hbA : ∀ d, μ.real (C d) ∈ Icc (bLowerA d) (bUpperA d) := by
    intro d
    have h1 : μ.real (C d) = 1 := Measure.dirac_real_apply_of_mem rfl
    rw [h1]
    cases d
    · exact ⟨le_rfl, le_rfl⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hiff := (hmain.2.2 bLowerA bUpperA hbA true).2.2.2.2.2.2.2.2.2.1
  apply hiff.mpr
  refine Or.inl ⟨false, by decide, ?_⟩
  change (0 : ℝ) < 1
  exact zero_lt_one

example : Icc (sSup (bLowerB '' Iic false)) (sInf (bUpperB '' Ici false)) ⊂
    Icc (bLowerB false) (bUpperB false) := by
  have hbB : ∀ d, μ.real (C d) ∈ Icc (bLowerB d) (bUpperB d) := by
    intro d
    have h1 : μ.real (C d) = 1 := Measure.dirac_real_apply_of_mem rfl
    rw [h1]
    cases d
    · exact ⟨le_rfl, one_le_two⟩
    · exact ⟨le_rfl, le_rfl⟩
  have hiff := (hmain.2.2 bLowerB bUpperB hbB false).2.2.2.2.2.2.2.2.2.1
  apply hiff.mpr
  refine Or.inr ⟨true, by decide, ?_⟩
  change (1 : ℝ) < 2
  exact one_lt_two

example : ¬ (Icc (sSup (bLowerA '' Iic false)) (sInf (bUpperA '' Ici false)) ⊂
    Icc (bLowerA false) (bUpperA false)) ∧
    sInf (bUpperA '' Ici false) - sSup (bLowerA '' Iic false) =
      bUpperA false - bLowerA false := by
  have hbA : ∀ d, μ.real (C d) ∈ Icc (bLowerA d) (bUpperA d) := by
    intro d
    have h1 : μ.real (C d) = 1 := Measure.dirac_real_apply_of_mem rfl
    rw [h1]
    cases d
    · exact ⟨le_rfl, le_rfl⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have h := hmain.2.2 bLowerA bUpperA hbA false
  have hnone : ¬ ((∃ d' < false, bLowerA false < bLowerA d') ∨
      (∃ d' > false, bUpperA d' < bUpperA false)) := by
    simp [bLowerA, bUpperA]
  have hnarrow : ¬ (sInf (bUpperA '' Ici false) - sSup (bLowerA '' Iic false) <
      bUpperA false - bLowerA false) := fun hlt =>
    hnone (h.2.2.2.2.2.2.2.2.1.mp hlt)
  refine ⟨fun hsub => hnone (h.2.2.2.2.2.2.2.2.2.1.mp hsub), ?_⟩
  exact le_antisymm (sub_le_sub h.2.2.2.2.2.2.1 h.2.2.2.2.2.1)
    (le_of_not_gt hnarrow)

-- When the past maximum and future minimum are attained, refinement computes them.
example : sSup (bLowerA '' Iic true) = 1 ∧ sInf (bUpperA '' Ici true) = 1 := by
  have hG : IsGreatest (bLowerA '' Iic true) 1 := by
    refine ⟨?_, ?_⟩
    · exact mem_image_of_mem _ (mem_Iic.mpr (show (false : Bool) ≤ true from by decide))
    · rw [mem_upperBounds]
      intro y hy
      rw [Set.mem_image] at hy
      obtain ⟨d', _, rfl⟩ := hy
      cases d' with
      | false =>
        change (1 : ℝ) ≤ 1
        exact le_rfl
      | true =>
        change (0 : ℝ) ≤ 1
        exact zero_le_one
  have hL : IsLeast (bUpperA '' Ici true) 1 := by
    refine ⟨?_, ?_⟩
    · exact mem_image_of_mem _ (mem_Ici.mpr le_rfl)
    · rw [mem_lowerBounds]
      intro y hy
      rw [Set.mem_image] at hy
      obtain ⟨d', _, rfl⟩ := hy
      cases d' with
      | false =>
        change (1 : ℝ) ≤ 1
        exact le_rfl
      | true =>
        change (1 : ℝ) ≤ 1
        exact le_rfl
  have hbA : ∀ d, μ.real (C d) ∈ Icc (bLowerA d) (bUpperA d) := by
    intro d
    have h1 : μ.real (C d) = 1 := Measure.dirac_real_apply_of_mem rfl
    rw [h1]
    cases d
    · exact ⟨le_rfl, le_rfl⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have h' : ∀ l u, IsGreatest (bLowerA '' Iic true) l →
      IsLeast (bUpperA '' Ici true) u →
      sSup (bLowerA '' Iic true) = l ∧ sInf (bUpperA '' Ici true) = u ∧
        μ.real (C true) ∈ Icc l u :=
    (hmain.2.2 bLowerA bUpperA hbA true).2.2.2.2.2.2.2.2.2.2
  have hcon := h' 1 1 hG hL
  exact ⟨hcon.1, hcon.2.1⟩

-- A uniform population on four people.
private noncomputable def μ4 : Measure (Fin 4) := (4 : ENNReal)⁻¹ • Measure.count

private instance : IsProbabilityMeasure μ4 := ⟨by
  have hcard : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
  have h4 : (((4 : ℕ)) : ENNReal) = 4 := by simp
  change ((4 : ENNReal)⁻¹ • (Measure.count : Measure (Fin 4))) Set.univ = 1
  rw [← Finset.coe_univ, smul_apply, smul_eq_mul, Measure.count_apply_finset, hcard,
    h4]
  exact ENNReal.inv_mul_cancel (by simp) (by decide)⟩

-- Mass of a finite set of people.
private lemma μ4_real_coe (s : Finset (Fin 4)) : μ4.real ↑s = s.card / 4 := by
  change (((4 : ENNReal)⁻¹ • (Measure.count : Measure (Fin 4))) ↑s).toReal = _
  rw [smul_apply, smul_eq_mul, Measure.count_apply_finset,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_natCast]
  ring

-- Infected people: person 2 is newly infected by the later date.
private def C4 : Bool → Set (Fin 4)
  | false => ↑({0, 1} : Finset (Fin 4))
  | true => ↑({0, 1, 2} : Finset (Fin 4))

-- Tested people.
private def T4 : Bool → Set (Fin 4) := fun _ => ↑({0, 1, 2} : Finset (Fin 4))

-- Positive tests: person 1 converts by the later date.
private def R4 : Bool → Set (Fin 4)
  | false => ↑({0} : Finset (Fin 4))
  | true => ↑({0, 1} : Finset (Fin 4))

private noncomputable def L4 : Bool → ℝ
  | false => 1 / 2
  | true => 1

private noncomputable def U4 : Bool → ℝ
  | false => 1 / 2
  | true => 1

private lemma mT4 (d : Bool) : μ4.real (T4 d) = 3 / 4 := by
  have hcard : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
  cases d <;> change μ4.real ↑({0, 1, 2} : Finset (Fin 4)) = _
    <;> rw [μ4_real_coe, hcard] <;> norm_num

private lemma mTu4 (d : Bool) : μ4.real ((T4 d)ᶜ) = 1 / 4 := by
  rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ, mT4 d]
  norm_num

private lemma mR4f : μ4.real (R4 false) = 1 / 4 := by
  have hcard : ({0} : Finset (Fin 4)).card = 1 := by decide
  change μ4.real ↑({0} : Finset (Fin 4)) = _
  rw [μ4_real_coe, hcard]; norm_num

private lemma mR4t : μ4.real (R4 true) = 1 / 2 := by
  have hcard : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
  change μ4.real ↑({0, 1} : Finset (Fin 4)) = _
  rw [μ4_real_coe, hcard]; norm_num

private lemma mC4f : μ4.real (C4 false) = 1 / 2 := by
  have hcard : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
  change μ4.real ↑({0, 1} : Finset (Fin 4)) = _
  rw [μ4_real_coe, hcard]; norm_num

private lemma mC4t : μ4.real (C4 true) = 3 / 4 := by
  have hcard : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
  change μ4.real ↑({0, 1, 2} : Finset (Fin 4)) = _
  rw [μ4_real_coe, hcard]; norm_num

private lemma hTR4f : T4 false ∩ R4 false = ↑({0} : Finset (Fin 4)) := by
  simp only [T4, R4]
  rw [← Finset.coe_inter]
  congr 1

private lemma hTR4t : T4 true ∩ R4 true = ↑({0, 1} : Finset (Fin 4)) := by
  simp only [T4, R4]
  rw [← Finset.coe_inter]
  congr 1

private lemma hstrat4f : T4 false ∩ (R4 false)ᶜ = ↑({1, 2} : Finset (Fin 4)) := by
  simp only [T4, R4]
  rw [← Set.sdiff_eq, ← Finset.coe_sdiff]
  congr 1

private lemma hstrat4t : T4 true ∩ (R4 true)ᶜ = ↑({2} : Finset (Fin 4)) := by
  simp only [T4, R4]
  rw [← Set.sdiff_eq, ← Finset.coe_sdiff]
  congr 1

private lemma hstratC4f :
    (T4 false ∩ (R4 false)ᶜ) ∩ C4 false = ↑({1} : Finset (Fin 4)) := by
  rw [hstrat4f]
  simp only [C4]
  rw [← Finset.coe_inter]
  congr 1

private lemma hstratC4t :
    (T4 true ∩ (R4 true)ᶜ) ∩ C4 true = ↑({2} : Finset (Fin 4)) := by
  rw [hstrat4t]
  simp only [C4]
  rw [← Finset.coe_inter]
  congr 1

private lemma hTC4f : T4 false ∩ C4 false = ↑({0, 1} : Finset (Fin 4)) := by
  simp only [T4, C4]
  rw [← Finset.coe_inter]
  congr 1

private lemma hTC4t : T4 true ∩ C4 true = ↑({0, 1, 2} : Finset (Fin 4)) := by
  simp only [T4, C4]
  rw [← Finset.coe_inter]
  congr 1

private lemma hTuC4f : (T4 false)ᶜ ∩ C4 false = ∅ := by
  have hsub : C4 false ⊆ T4 false := Finset.coe_subset.mpr (by decide)
  rw [Set.inter_comm, ← Set.sdiff_eq]
  exact Set.sdiff_eq_empty.mpr hsub

private lemma hTuC4t : (T4 true)ᶜ ∩ C4 true = ∅ := by
  have hsub : C4 true ⊆ T4 true := Finset.coe_subset.mpr (by decide)
  rw [Set.inter_comm, ← Set.sdiff_eq]
  exact Set.sdiff_eq_empty.mpr hsub

private lemma hπ4f : μ4[|T4 false].real (R4 false) = 1 / 3 := by
  rw [ProbabilityRaising.condReal_apply MeasurableSet.of_discrete, hTR4f, mT4 false,
    μ4_real_coe, show (({0} : Finset (Fin 4)).card) = 1 by decide]
  norm_num

private lemma hπ4t : μ4[|T4 true].real (R4 true) = 2 / 3 := by
  rw [ProbabilityRaising.condReal_apply MeasurableSet.of_discrete, hTR4t, mT4 true,
    μ4_real_coe, show (({0, 1} : Finset (Fin 4)).card) = 2 by decide]
  norm_num

private lemma hRc4f : μ4[|T4 false].real ((R4 false)ᶜ) = 2 / 3 := by
  rw [ProbabilityRaising.condReal_apply MeasurableSet.of_discrete, hstrat4f, mT4 false,
    μ4_real_coe, show (({1, 2} : Finset (Fin 4)).card) = 2 by decide]
  norm_num

private lemma hRc4t : μ4[|T4 true].real ((R4 true)ᶜ) = 1 / 3 := by
  rw [ProbabilityRaising.condReal_apply MeasurableSet.of_discrete, hstrat4t, mT4 true,
    μ4_real_coe, show (({2} : Finset (Fin 4)).card) = 1 by decide]
  norm_num

private lemma hCt4f : μ4[|T4 false].real (C4 false) = 2 / 3 := by
  rw [ProbabilityRaising.condReal_apply MeasurableSet.of_discrete, hTC4f, mT4 false,
    μ4_real_coe, show (({0, 1} : Finset (Fin 4)).card) = 2 by decide]
  norm_num

private lemma hCt4t : μ4[|T4 true].real (C4 true) = 1 := by
  rw [ProbabilityRaising.condReal_apply MeasurableSet.of_discrete, hTC4t, mT4 true,
    μ4_real_coe, show (({0, 1, 2} : Finset (Fin 4)).card) = 3 by decide]
  norm_num

private lemma hCu4f : μ4[|(T4 false)ᶜ].real (C4 false) = 0 := by
  rw [ProbabilityRaising.condReal_apply MeasurableSet.of_discrete, hTuC4f,
    measureReal_empty, zero_div]

private lemma hCu4t : μ4[|(T4 true)ᶜ].real (C4 true) = 0 := by
  rw [ProbabilityRaising.condReal_apply MeasurableSet.of_discrete, hTuC4t,
    measureReal_empty, zero_div]

private lemma hCn4f : μ4[|T4 false ∩ (R4 false)ᶜ].real (C4 false) = 1 / 2 := by
  rw [ProbabilityRaising.condReal_apply MeasurableSet.of_discrete, hstratC4f, hstrat4f,
    μ4_real_coe, μ4_real_coe, show (({1} : Finset (Fin 4)).card) = 1 by decide,
    show (({1, 2} : Finset (Fin 4)).card) = 2 by decide]
  norm_num

private lemma hCn4t : μ4[|T4 true ∩ (R4 true)ᶜ].real (C4 true) = 1 := by
  rw [ProbabilityRaising.condReal_apply MeasurableSet.of_discrete, hstratC4t, hstrat4t,
    μ4_real_coe, show (({2} : Finset (Fin 4)).card) = 1 by decide]
  norm_num

private lemma hC4 : ∀ d, MeasurableSet (C4 d) := fun _ => MeasurableSet.of_discrete

private lemma hT4 : ∀ d, MeasurableSet (T4 d) := fun _ => MeasurableSet.of_discrete

private lemma hR4 : ∀ d, MeasurableSet (R4 d) := fun _ => MeasurableSet.of_discrete

private lemma hRT4 : ∀ d, R4 d ⊆ T4 d := by
  intro d
  cases d
  · exact Finset.coe_subset.mpr (by decide)
  · exact Finset.coe_subset.mpr (by decide)

private lemma hspec4 : ∀ d, μ4.real (R4 d \ C4 d) = 0 := by
  intro d
  cases d
  · have h : R4 false \ C4 false = ∅ :=
      Set.sdiff_eq_empty.mpr (Finset.coe_subset.mpr (by decide))
    rw [h, measureReal_empty]
  · have h : R4 true \ C4 true = ∅ :=
      Set.sdiff_eq_empty.mpr (Finset.coe_subset.mpr (by decide))
    rw [h, measureReal_empty]

private lemma h104 :
    ∀ d, μ4[|T4 d ∩ (R4 d)ᶜ].real (C4 d) ∈ Icc (L4 d) (U4 d) := by
  intro d
  cases d
  · rw [hCn4f]; exact ⟨le_rfl, le_rfl⟩
  · rw [hCn4t]; exact ⟨le_rfl, le_rfl⟩

private lemma htest4 :
    ∀ d, μ4[|(T4 d)ᶜ].real (C4 d) ≤ μ4[|T4 d].real (C4 d) := by
  intro d
  cases d
  · rw [hCu4f, hCt4f]; norm_num
  · rw [hCu4t, hCt4t]; norm_num

private lemma hcumul4 : ∀ d' d, d' ≤ d → C4 d' ⊆ C4 d := by
  intro d' d hle
  cases d' <;> cases d
  · exact Subset.rfl
  · exact Finset.coe_subset.mpr (by decide)
  · exact absurd hle (by decide)
  · exact Subset.rfl

private theorem hmain4 :
    let π := fun d => μ4[|T4 d].real (R4 d)
    let U₀ := fun d => π d + U4 d * (1 - π d)
    let lower := fun d => μ4.real (R4 d) + L4 d * (1 - π d) * μ4.real (T4 d)
    let upper := fun d => μ4.real (R4 d) + U4 d * (1 - π d) * μ4.real (T4 d) +
      U₀ d * μ4.real ((T4 d)ᶜ)
    (∀ d,
      μ4.real (R4 d) = π d * μ4.real (T4 d) ∧
      (0 < μ4.real (T4 d) → μ4[|T4 d].real ((R4 d)ᶜ) = 1 - π d) ∧
      U₀ d = U4 d + (1 - U4 d) * π d ∧
      μ4[|T4 d].real (C4 d) ∈
        Icc (π d + L4 d * (1 - π d)) (U₀ d) ∧
      μ4[|(T4 d)ᶜ].real (C4 d) ∈ Icc 0 (U₀ d) ∧
      μ4.real (C4 d) ∈ Icc (lower d) (upper d)) ∧
    Monotone (fun d => μ4.real (C4 d)) ∧
    (∀ (bLower bUpper : Bool → ℝ),
      (∀ d, μ4.real (C4 d) ∈ Icc (bLower d) (bUpper d)) → ∀ d,
      let past := bLower '' Iic d
      let future := bUpper '' Ici d
      let refinedLower := sSup past
      let refinedUpper := sInf future
      past.Nonempty ∧ BddAbove past ∧ future.Nonempty ∧ BddBelow future ∧
      μ4.real (C4 d) ∈ Icc refinedLower refinedUpper ∧
      bLower d ≤ refinedLower ∧ refinedUpper ≤ bUpper d ∧
      Icc refinedLower refinedUpper ⊆ Icc (bLower d) (bUpper d) ∧
      (refinedUpper - refinedLower < bUpper d - bLower d ↔
        (∃ d' < d, bLower d < bLower d') ∨
        (∃ d' > d, bUpper d' < bUpper d)) ∧
      (Icc refinedLower refinedUpper ⊂ Icc (bLower d) (bUpper d) ↔
        (∃ d' < d, bLower d < bLower d') ∨
        (∃ d' > d, bUpper d' < bUpper d)) ∧
      (∀ l u, IsGreatest past l → IsLeast future u →
        refinedLower = l ∧ refinedUpper = u ∧ μ4.real (C4 d) ∈ Icc l u)) :=
  infectionRate_bounds_testing_temporalMonotonicity
    μ4 C4 T4 R4 L4 U4 hC4 hT4 hR4 hRT4 hspec4 h104 htest4 hcumul4

private lemma hper4 (d : Bool) :
    μ4.real (R4 d) = μ4[|T4 d].real (R4 d) * μ4.real (T4 d) ∧
    (0 < μ4.real (T4 d) → μ4[|T4 d].real ((R4 d)ᶜ) = 1 - μ4[|T4 d].real (R4 d)) ∧
    (μ4[|T4 d].real (R4 d) + U4 d * (1 - μ4[|T4 d].real (R4 d)) =
      U4 d + (1 - U4 d) * μ4[|T4 d].real (R4 d)) ∧
    μ4[|T4 d].real (C4 d) ∈ Icc (μ4[|T4 d].real (R4 d) + L4 d * (1 - μ4[|T4 d].real (R4 d)))
      (μ4[|T4 d].real (R4 d) + U4 d * (1 - μ4[|T4 d].real (R4 d))) ∧
    μ4[|(T4 d)ᶜ].real (C4 d) ∈ Icc 0
      (μ4[|T4 d].real (R4 d) + U4 d * (1 - μ4[|T4 d].real (R4 d))) ∧
    μ4.real (C4 d) ∈ Icc (μ4.real (R4 d) + L4 d * (1 - μ4[|T4 d].real (R4 d)) * μ4.real (T4 d))
      (μ4.real (R4 d) + U4 d * (1 - μ4[|T4 d].real (R4 d)) * μ4.real (T4 d) +
        (μ4[|T4 d].real (R4 d) + U4 d * (1 - μ4[|T4 d].real (R4 d))) * μ4.real ((T4 d)ᶜ)) :=
  hmain4.1 d

private lemma hmono4 : Monotone (fun d => μ4.real (C4 d)) := hmain4.2.1

-- At the earlier date the population interval is [1/2, 2/3], with untested term (2/3)·(1/4).
example : μ4.real (C4 false) ∈ Icc (1/2 : ℝ) (2/3) := by
  have h6 := (hper4 false).2.2.2.2.2
  rw [mR4f, hπ4f, mT4 false, mTu4 false] at h6
  simp only [L4, U4] at h6
  norm_num at h6
  exact h6

-- At the later date the population interval is [3/4, 1], with untested term 1·(1/4).
-- The endpoints are proved separately: simplifying the `· ≤ 1` side in place would
-- discharge it via `measureReal_le_one`.
example : μ4.real (C4 true) ∈ Icc (3/4 : ℝ) 1 := by
  have h6 := (hper4 true).2.2.2.2.2
  have hlo : μ4.real (R4 true) + L4 true * (1 - μ4[|T4 true].real (R4 true)) *
      μ4.real (T4 true) = 3 / 4 := by
    rw [mR4t, hπ4t, mT4 true]
    simp only [L4]
    norm_num
  have hhi : μ4.real (R4 true) + U4 true * (1 - μ4[|T4 true].real (R4 true)) *
      μ4.real (T4 true) +
      (μ4[|T4 true].real (R4 true) + U4 true * (1 - μ4[|T4 true].real (R4 true))) *
        μ4.real ((T4 true)ᶜ) = 1 := by
    rw [mR4t, hπ4t, mT4 true, mTu4 true]
    simp only [U4]
    norm_num
  rw [hlo, hhi] at h6
  exact h6

-- Positivity rates: 1/3 at the earlier date, 2/3 at the later date.
example : μ4[|T4 false].real (R4 false) = 1/3 ∧ μ4[|T4 true].real (R4 true) = 2/3 :=
  ⟨hπ4f, hπ4t⟩

-- The complement identity with interior values at the earlier date: 2/3 = 1 - 1/3.
example : μ4[|T4 false].real ((R4 false)ᶜ) = 1 - μ4[|T4 false].real (R4 false) := by
  have hpos : 0 < μ4.real (T4 false) := by rw [mT4 false]; norm_num
  have hcomp := (hper4 false).2.1 hpos
  rw [hRc4f, hπ4f] at hcomp ⊢
  exact hcomp

-- The complement identity at the later date: 1/3 = 1 - 2/3.
example : μ4[|T4 true].real ((R4 true)ᶜ) = 1 - μ4[|T4 true].real (R4 true) := by
  have hpos : 0 < μ4.real (T4 true) := by rw [mT4 true]; norm_num
  have hcomp := (hper4 true).2.1 hpos
  rw [hRc4t, hπ4t] at hcomp ⊢
  exact hcomp

-- The untested have positive mass at both dates.
example : 0 < μ4.real ((T4 false)ᶜ) ∧ 0 < μ4.real ((T4 true)ᶜ) := by
  have h1 : 0 < μ4.real ((T4 false)ᶜ) := by rw [mTu4 false]; norm_num
  have h2 : 0 < μ4.real ((T4 true)ᶜ) := by rw [mTu4 true]; norm_num
  exact ⟨h1, h2⟩

-- The tested-negative stratum has positive mass at both dates.
example : μ4.real (T4 false ∩ (R4 false)ᶜ) = 1/2 ∧
    μ4.real (T4 true ∩ (R4 true)ᶜ) = 1/4 := by
  have e1 : μ4.real (T4 false ∩ (R4 false)ᶜ) = 1/2 := by
    rw [hstrat4f, μ4_real_coe, show (({1, 2} : Finset (Fin 4)).card) = 2 by decide]
    norm_num
  have e2 : μ4.real (T4 true ∩ (R4 true)ᶜ) = 1/4 := by
    rw [hstrat4t, μ4_real_coe, show (({2} : Finset (Fin 4)).card) = 1 by decide]
    norm_num
  exact ⟨e1, e2⟩

-- The infection rate rises across the two dates.
example : μ4.real (C4 false) ≤ μ4.real (C4 true) := hmono4 (by decide)

end DomainsTest.Biology.Epidemiology.TestingTemporalMonotonicity
