/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import MathlibExt.Probability.NearestNeighborEnvironment

/-! # Regressions for IID nearest-neighbor environments -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators ProbabilityTheory

namespace MathlibExt.Probability.NearestNeighborEnvironment

private def site (k : ℤ) : Site 1 := fun _ ↦ k

private lemma site_inj {j k : ℤ} : site j = site k ↔ j = k :=
  ⟨fun h ↦ congrFun h 0, congrArg site⟩

private def row (a b : ℝ≥0∞) (h : a + b = 1) : Row 1 :=
  ⟨fun e ↦ if e.2 then a else b, by simpa [Fintype.sum_prod_type] using h⟩

private def rightRow : Row 1 := row 1 0 (add_zero 1)
private def leftRow : Row 1 := row 0 1 (zero_add 1)

private lemma translate_right (k : ℤ) :
    site k + displacement ((0 : Fin 1), true) = site (k + 1) := by
  funext i
  fin_cases i
  simp [site, displacement_apply]

private lemma translate_left (k : ℤ) :
    site k + displacement ((0 : Fin 1), false) = site (k - 1) := by
  funext i
  fin_cases i
  simp [site, displacement_apply, sub_eq_add_neg]

private lemma transition_right (ω : Environment 1) (k : ℤ) :
    transition ω (site k) {site (k + 1)} = (ω (site k)).val (0, true) := by
  rw [transition_apply _ _ (measurableSet_singleton _)]
  have h : k - 1 ≠ k + 1 := by omega
  simp [Fintype.sum_prod_type, translate_left, translate_right,
    Set.indicator, site_inj, h]

private lemma transition_left (ω : Environment 1) (k : ℤ) :
    transition ω (site k) {site (k - 1)} = (ω (site k)).val (0, false) := by
  rw [transition_apply _ _ (measurableSet_singleton _)]
  have h : k + 1 ≠ k - 1 := by omega
  simp [Fintype.sum_prod_type, translate_left, translate_right,
    Set.indicator, site_inj, h]

example (ν : Measure (Row 0)) : ¬ IsProbabilityMeasure ν := by
  intro h
  have hempty : (univ : Set (Row 0)) = ∅ := by
    ext p
    exact isEmptyElim p
  simpa only [hempty, measure_empty, zero_ne_one] using h.measure_univ

example (ω : Environment 1) : quenchedLaw ω (site 7) {p | p 0 = site 7} = 1 := by
  have hm := measurable_pi_apply (X := fun _ : ℕ ↦ Site 1) 0
  change quenchedLaw ω (site 7) ((fun p : Path 1 ↦ p 0) ⁻¹' {site 7}) = 1
  rw [← Measure.map_apply hm (measurableSet_singleton _), quenchedLaw_map_zero]
  simp

example : Measurable (fun ω : Environment 1 ↦ quenchedLaw ω (site 7)) :=
  measurable_quenchedLaw _

example : MeasurableSet {p : Path 1 | EscapesInDirection (fun _ ↦ 1) p} :=
  measurableSet_escapesInDirection _

example : transition (fun _ ↦ rightRow) (site 7) {site 8} = 1 := by
  simpa [rightRow, row] using transition_right (fun _ ↦ rightRow) 7

example : transition (fun _ ↦ rightRow) (site 7) {site 7} = 0 := by
  rw [transition_apply _ _ (measurableSet_singleton _), Fintype.sum_prod_type,
    Fin.sum_univ_one, Fintype.sum_bool, translate_right, translate_left]
  simp [Set.indicator, site_inj]

example : quenchedLaw (fun _ ↦ rightRow) (site 7)
    {p | ∀ k ≤ 2, p k = site (7 + (k : ℤ))} = 1 := by
  rw [quenchedLaw_prefix]
  have h7 : transition (fun _ ↦ rightRow) (site 7) {site 8} = 1 := by
    simpa [rightRow, row] using transition_right (fun _ ↦ rightRow) 7
  have h8 : transition (fun _ ↦ rightRow) (site 8) {site 9} = 1 := by
    simpa [rightRow, row] using transition_right (fun _ ↦ rightRow) 8
  simp [Finset.prod_range_succ, Set.indicator, h7, h8]

private noncomputable def rowLaw : Measure (Row 1) :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac rightRow + Measure.dirac leftRow)

private instance : IsProbabilityMeasure rowLaw := by
  constructor
  simp only [rowLaw, smul_apply, add_apply, measure_univ, smul_eq_mul, one_add_one_eq_two]
  rw [ENNReal.inv_mul_cancel] <;> norm_num

private lemma deterministic_at_origin :
    ∀ᵐ ω ∂iidLaw rowLaw, ω (site 0) ∈ ({rightRow, leftRow} : Set (Row 1)) := by
  have hset : MeasurableSet ({rightRow, leftRow} : Set (Row 1)) :=
    (measurableSet_singleton leftRow).insert rightRow
  have hm : Measurable (fun ω : Environment 1 ↦ ω (site 0)) := measurable_pi_apply _
  apply (ae_map_iff hm.aemeasurable hset).mp
  rw [iidLaw_map_eval]
  have hr : rightRow ∉ ({rightRow, leftRow} : Set (Row 1))ᶜ := by simp
  have hl : leftRow ∉ ({rightRow, leftRow} : Set (Row 1))ᶜ := by simp
  rw [ae_iff]
  change rowLaw ({rightRow, leftRow} : Set (Row 1))ᶜ = 0
  rw [rowLaw, smul_apply, add_apply, Measure.dirac_apply' _ hset.compl,
    Measure.dirac_apply' _ hset.compl, Set.indicator_of_notMem hr, Set.indicator_of_notMem hl,
    add_zero, smul_zero]

private def revisit (n : ℕ) : Site 1 :=
  site (if n = 1 then 1 else if n = 3 then -1 else 0)

-- This is impossible in the once-sampled deterministic-row model: the two departures from
-- 0 would require different rows. A walk using the averaged row instead gives it mass 1/8.
example : annealedLaw rowLaw (site 0) {p | ∀ k ≤ 3, p k = revisit k} = 0 := by
  rw [annealedLaw_apply _ _ (measurableSet_prefix 3 revisit)]
  calc
    _ = ∫⁻ _ : Environment 1, 0 ∂iidLaw rowLaw := by
      apply lintegral_congr_ae
      filter_upwards [deterministic_at_origin] with ω hω
      rw [quenchedLaw_prefix]
      have h0 : revisit 0 = site 0 := rfl
      have h1 : revisit 1 = site 1 := rfl
      have h2 : revisit 2 = site 0 := rfl
      have h3 : revisit 3 = site (-1) := rfl
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, zero_add, one_mul,
        h0, h1, h2, h3, Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply]
      have hh₀ := transition_right ω 0
      have hh₂ := transition_left ω 0
      norm_num at hh₀ hh₂
      rw [hh₀, hh₂]
      rcases (show ω (site 0) = rightRow ∨ ω (site 0) = leftRow by simpa using hω) with h | h
      · simp [h, rightRow, row]
      · simp [h, leftRow, row]
    _ = 0 := lintegral_zero

example : annealedLaw rowLaw (site 7) univ = 1 := measure_univ

example : (annealedLaw rowLaw (site 7)).map (fun p ↦ p 0) = Measure.dirac (site 7) :=
  annealedLaw_map_zero _ _

end MathlibExt.Probability.NearestNeighborEnvironment
