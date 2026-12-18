/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.StemCellDivisionStemCellDivisionModel
import Mathlib.Probability.Independence.InfinitePi

/-!
# Tests for the stem-cell division model

Exercise each fate at the first division and both critical transition laws for a forest of
two founders with all three fates having positive probability.
-/

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.StemCellDivisionWanted MathlibExt.Probability.LinearBirthDeath
open scoped ENNReal

namespace DomainsTest.Biology.Dynamics.StemCellDivisionStemCellDivisionModel

private def firstFate (fate : Fin 3) (v : ℕ × ℕ) (_ : Unit) : ℝ × Fin 3 :=
  if v.2 = 0 then (1, fate) else (2, 2)

example (fate : Fin 3) : truncatedCount (firstFate fate) 2 0 0 (1 / 2) () = 1 := by
  norm_num [truncatedCount, firstFate]

example : truncatedCount (firstFate 0) 2 0 0 1 () = 0 := by
  norm_num [truncatedCount, firstFate]

example : truncatedCount (firstFate 1) 2 0 0 1 () = 1 := by
  norm_num [truncatedCount, firstFate]

example : truncatedCount (firstFate 2) 2 0 0 1 () = 2 := by
  norm_num [truncatedCount, firstFate]

example : truncatedCount (firstFate 2) 1 0 0 1 () = 0 := by
  norm_num [truncatedCount, firstFate]

private abbrev Forest := ℕ × ℕ → ℝ × Fin 3

private noncomputable def eventLaw : Measure (ℝ × Fin 3) :=
  (expMeasure 2).prod (divisionLaw (1 / 4) (1 / 4))

private instance : IsProbabilityMeasure eventLaw := by
  have := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 2)
  have : IsProbabilityMeasure (divisionLaw (1 / 4) (1 / 4)) := by
    constructor
    simp only [divisionLaw, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  unfold eventLaw
  infer_instance

private noncomputable def forestLaw : Measure Forest := Measure.infinitePi fun _ ↦ eventLaw

private instance : IsProbabilityMeasure forestLaw := by
  unfold forestLaw
  infer_instance

private def event (a : ℕ × ℕ) (ω : Forest) : ℝ × Fin 3 := ω a

example :
    (∀ᵐ ω ∂forestLaw, ∃ d₀ : ℕ, ∀ d ≥ d₀,
      truncatedCount event d 1 0 2 ω = lineageCount event 1 2 ω) ∧
    (∀ᵐ ω ∂forestLaw, stemCount event 2 0 ω = 2 ∧
      (stemCount event 2 1 ω = 0 → stemCount event 2 3 ω = 0)) ∧
    Measurable (stemCount event 2 2) ∧
    forestLaw.real {ω | stemCount event 2 2 ω = 0} = 1 / 4 ∧
    forestLaw[fun ω => if stemCount event 2 3 ω = 0 then (1 : ℝ) else 0 |
      countHistory (stemCount event 2) 1] =ᵐ[forestLaw]
        fun ω ↦ (1 / 2 : ℝ) ^ stemCount event 2 1 ω := by
  have hlaw (a : ℕ × ℕ) : HasLaw (event a) eventLaw forestLaw :=
    (measurePreserving_eval_infinitePi (fun _ ↦ eventLaw) a).hasLaw
  have hind : iIndepFun event forestLaw :=
    iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id
  obtain ⟨hstable, hstart, hmeas, hcrit⟩ :=
    stem_cell_division_model forestLaw 2 (1 / 4) (1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2
      event (fun a ↦ measurable_pi_apply a) hlaw hind
  obtain ⟨hmarg, hcond⟩ := hcrit (1 / 4) (by norm_num) rfl rfl
  refine ⟨hstable 1 2 (by norm_num), ?_, hmeas 2 (by norm_num), ?_, ?_⟩
  · filter_upwards [hstart] with ω hω
    exact ⟨hω.1, hω.2 1 3 (by norm_num) (by norm_num)⟩
  · rw [hmarg 2 (by norm_num) 0, transitionProb_zero_right]
    norm_num [extinctionProb]
  · filter_upwards [hcond 1 2 (by norm_num) (by norm_num) 0] with ω hω
    rw [show (1 : ℝ) + 2 = 3 by norm_num] at hω
    rw [hω, transitionProb_zero_right]
    norm_num [extinctionProb]

end DomainsTest.Biology.Dynamics.StemCellDivisionStemCellDivisionModel
