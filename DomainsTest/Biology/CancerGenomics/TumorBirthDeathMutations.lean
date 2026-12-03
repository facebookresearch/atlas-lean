/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.TumorBirthDeathMutations

/-! # Tests for the birth–death tumour with neutral mutations -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval ENNReal
open Domains.Biology.CancerGenomics.TumorSiteFrequencySpectrum

namespace DomainsTest.Biology.CancerGenomics.TumorBirthDeathMutations

-- The noise law is a probability measure (here with one mutation per daughter).
example : IsProbabilityMeasure (noiseLaw (Measure.dirac 1)) := inferInstance

/-- Pure birth: division rate `1`, death rate `0`. -/
noncomputable def pureBirth : BirthDeathParams := ⟨1, 0, le_rfl, one_pos⟩

/-- The noise point with every clock and fate coordinate `1/2` and one new mutation per cell. -/
noncomputable def halfNoise : Noise := (fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩, fun _ ↦ 1)

lemma lifetime_halfNoise (v : Cell) : pureBirth.lifetime halfNoise v = Real.log 2 := by
  simp [BirthDeathParams.lifetime, halfNoise, pureBirth]

lemma isBorn_halfNoise : ∀ v : Cell, pureBirth.IsBorn halfNoise v
  | [] => trivial
  | _ :: v => ⟨isBorn_halfNoise v, by
      norm_num [BirthDeathParams.Divides, halfNoise, pureBirth]⟩

lemma birthTime_halfNoise : ∀ v : Cell, pureBirth.birthTime halfNoise v = v.length * Real.log 2
  | [] => by simp [BirthDeathParams.birthTime]
  | _ :: v => by
      simp only [BirthDeathParams.birthTime, birthTime_halfNoise v, lifetime_halfNoise,
        List.length_cons, Nat.cast_add, Nat.cast_one]
      ring

/-- At time `log 2` exactly the two daughters of the root are alive. -/
lemma isAlive_halfNoise (v : Cell) :
    pureBirth.IsAlive halfNoise (Real.log 2) v ↔ v.length = 1 := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  simp only [BirthDeathParams.IsAlive, isBorn_halfNoise, birthTime_halfNoise, lifetime_halfNoise,
    true_and]
  constructor
  · rintro ⟨h1, h2⟩
    have a : (v.length : ℝ) ≤ 1 := by nlinarith
    have b : (0 : ℝ) < v.length := by nlinarith
    have a' : v.length ≤ 1 := by exact_mod_cast a
    have b' : 0 < v.length := by exact_mod_cast b
    omega
  · intro h
    rw [h]
    constructor <;> push_cast <;> linarith

lemma cloneSize_halfNoise (v : Cell) :
    pureBirth.cloneSize halfNoise (Real.log 2) v =
      if v = [] then 2 else if v.length = 1 then 1 else 0 := by
  simp only [BirthDeathParams.cloneSize, isAlive_halfNoise]
  rcases v with _ | ⟨b, _ | ⟨c, v⟩⟩
  · have : {u : Cell | [] <:+ u ∧ u.length = 1} = {[false], [true]} := by
      ext u
      rcases u with _ | ⟨a, _ | ⟨_, _⟩⟩
      · simp
      · cases a <;> simp
      · simp
    simp only [this, ↓reduceIte]
    exact Set.encard_pair (by simp)
  · have : {u : Cell | [b] <:+ u ∧ u.length = 1} = {[b]} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact (h1.eq_of_length (by simp [h2])).symm
      · rintro rfl
        simp
    simp [this]
  · have : {u : Cell | b :: c :: v <:+ u ∧ u.length = 1} = ∅ := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h1 h2
      have := h1.length_le
      simp at this
      omega
    simp [this]

/-- At time `log 2`, each daughter's single mutation is carried by exactly one cell:
`S₁(log 2) = 2`. -/
example : pureBirth.siteFrequencySpectrum halfNoise (Real.log 2) 1 = 2 := by
  have hf : (fun v : Cell ↦ if pureBirth.cloneSize halfNoise (Real.log 2) v = ((1 : ℕ) : ℕ∞)
      then (newMutations halfNoise v : ℝ≥0∞) else 0) =
      fun v ↦ if v = [false] ∨ v = [true] then 1 else 0 := by
    funext v
    rw [cloneSize_halfNoise]
    rcases v with _ | ⟨b, _ | ⟨c, v⟩⟩
    · simp
    · cases b <;> simp [newMutations, halfNoise]
    · simp
  rw [BirthDeathParams.siteFrequencySpectrum, hf, tsum_eq_sum (s := {[false], [true]})
    (fun v hv ↦ by simp_all), Finset.sum_pair (by simp)]
  simp only [List.cons.injEq, Bool.false_eq_true, and_true, or_false, ↓reduceIte,
    Bool.true_eq_false, or_true]
  exact one_add_one_eq_two

/-- The root carries no new mutation, so no mutation is in both cells: `S₂(log 2) = 0`. -/
example : pureBirth.siteFrequencySpectrum halfNoise (Real.log 2) 2 = 0 := by
  rw [BirthDeathParams.siteFrequencySpectrum]
  refine tsum_eq_zero_iff.2 fun v ↦ ?_
  rw [cloneSize_halfNoise]
  rcases v with _ | ⟨b, _ | ⟨c, v⟩⟩
  · simp [newMutations]
  · simp
  · simp

-- At time `log 2` the tumour has two cells, so it reaches size `2`.
example : pureBirth.population halfNoise (Real.log 2) = 2 := by
  have h := cloneSize_halfNoise []
  simp only [BirthDeathParams.cloneSize, List.nil_suffix, true_and, ↓reduceIte] at h
  exact h

example : halfNoise ∈ pureBirth.reachesSize 2 := by
  refine ⟨Real.log 2, (Real.log_pos one_lt_two).le, ?_⟩
  have h := cloneSize_halfNoise []
  simp only [BirthDeathParams.cloneSize, List.nil_suffix, true_and, ↓reduceIte] at h
  exact_mod_cast h

end DomainsTest.Biology.CancerGenomics.TumorBirthDeathMutations
