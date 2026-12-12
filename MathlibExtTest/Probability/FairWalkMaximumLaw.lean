/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FairWalkMaximumLaw
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic

/-! # Tests for the distribution of the maximum of a fair simple walk -/

open MeasureTheory ProbabilityTheory ProbabilityTheory.SimpleRandomWalkMaximum

namespace MathlibExtTest.Probability.FairWalkMaximumLaw

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (X : ℕ → Ω → ℤ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
  (hf : ∀ i, μ {ω | X i ω = 1} = 1 / 2 ∧ μ {ω | X i ω = -1} = 1 / 2)

-- All six possible maxima in five steps, including both parity branches and level zero.
example (k : Fin 6) :
    μ.real {ω | partialSups (fun j ↦ walkPosition X j ω) 5 = (k : ℕ)} =
      ![10, 10, 5, 5, 1, 1] k / 32 := by
  obtain ⟨hmass, hep, _⟩ := maximum_distribution μ X hm hi hf 5
  have h := (hmass (k : ℕ) (by positivity)).2.2
  simp_rw [hep] at h
  fin_cases k <;> norm_num [Nat.choose] at h ⊢ <;> exact h

-- The negative endpoint -3 has the same mass as +3 at time five.
example : μ.real {ω | walkPosition X 5 ω = -3} = 5 / 32 := by
  have h := (maximum_distribution μ X hm hi hf 5).2.1 (-3)
  norm_num [Nat.choose] at h ⊢
  exact h

-- At zero steps the path has maximum zero with certainty.
example : μ.real {ω | partialSups (fun j ↦ walkPosition X j ω) 0 = 0} = 1 := by
  obtain ⟨h, he, _⟩ := maximum_distribution μ X hm hi hf 0
  have hh := (h 0 le_rfl).2.2
  simp_rw [he] at hh
  simpa using hh

-- At level zero the tail is one. With four steps and return mass 6/16 this gives
-- a strict positive-endpoint tail of 5/16, testing the factor two in the tail identity.
example : μ.real {ω | 0 < walkPosition X 4 ω} = 5 / 16 := by
  obtain ⟨h, he, _⟩ := maximum_distribution μ X hm hi hf 4
  have ht := (h 0 le_rfl).1
  have hevent : {ω | (0 : ℤ) ≤ partialSups (fun j ↦ walkPosition X j ω) 4} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun ω ↦ by
      simpa [walkPosition] using
        le_partialSups_of_le (fun j ↦ walkPosition X j ω) (by decide : 0 ≤ 4)
  rw [hevent, he] at ht
  norm_num [Nat.choose] at ht
  linarith

-- Realize the model by the coordinate process on the infinite product of fair sign laws.
example : ∃ P : Measure (ℕ → ℤ), IsProbabilityMeasure P ∧
    P.real {ω | partialSups (fun k ↦ walkPosition (fun i (w : ℕ → ℤ) ↦ w i) k ω) 5 = 4} =
      1 / 32 := by
  let ν := bernoulliMeasure (1 : ℤ) (-1) ⟨1 / 2, by constructor <;> norm_num⟩
  let P := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let X := fun (i : ℕ) (ω : ℕ → ℤ) ↦ ω i
  have hi : iIndepFun X P := iIndepFun_infinitePi (X := fun _ (z : ℤ) ↦ z) fun _ ↦ measurable_id
  have hf (i : ℕ) : P {ω | X i ω = 1} = 1 / 2 ∧ P {ω | X i ω = -1} = 1 / 2 := by
    have h := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i
    change P (X i ⁻¹' {1}) = _ ∧ P (X i ⁻¹' {-1}) = _
    rw [h.measure_preimage (measurableSet_singleton _).nullMeasurableSet,
      h.measure_preimage (measurableSet_singleton _).nullMeasurableSet]
    constructor
    · rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by decide)
        (by decide), ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
      change ENNReal.ofReal (1 / 2) = _
      norm_num [ENNReal.ofReal_div_of_pos]
    · rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by decide)
        (by decide), ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
      change ENNReal.ofReal (1 - 1 / 2) = _
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
      norm_num [ENNReal.ofReal_div_of_pos]
  obtain ⟨h, he, _⟩ := maximum_distribution P X (fun i ↦ measurable_pi_apply i) hi hf 5
  have hp := (h 4 (by norm_num)).2.2
  simp_rw [he] at hp
  exact ⟨P, inferInstance, by norm_num [Nat.choose] at hp ⊢; exact hp⟩

end MathlibExtTest.Probability.FairWalkMaximumLaw
