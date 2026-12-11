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
open Domains.Biology.CancerGenomics.BirthDeathTumourTree (Cell Noise IsAlive BornBy IsBorn
  IsDescendant birthTime lifetime Divides newMutations Survives)

namespace DomainsTest.Biology.CancerGenomics.TumorBirthDeathMutations

-- The noise law is a probability measure (here with one mutation per daughter).
example : IsProbabilityMeasure (noiseLaw (Measure.dirac 1)) := inferInstance

-- With Poisson counts it is the noise law of the birth–death tumour tree.
example :
    noiseLaw (poissonMeasure 2) = Domains.Biology.CancerGenomics.BirthDeathTumourTree.noiseLaw 2 :=
  noiseLaw_poissonMeasure 2

/-- Pure birth: division rate `1`, death rate `0`. -/
noncomputable def pureBirth : BirthDeathParams := ⟨1, 0, le_rfl, one_pos⟩

/-- The noise point with both uniform coordinates `1/2` and one new mutation at every cell. -/
noncomputable def halfNoise : Noise :=
  fun _ ↦ (⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩, 1)

lemma lifetime_halfNoise (c : Cell) :
    lifetime pureBirth.divisionRate pureBirth.deathRate halfNoise c = Real.log 2 := by
  simp [lifetime, halfNoise, pureBirth]

lemma isBorn_halfNoise : ∀ p : List Bool,
    IsBorn 1 pureBirth.divisionRate pureBirth.deathRate halfNoise 0 p
  | [] => by simp [IsBorn]
  | _ :: p => ⟨isBorn_halfNoise p, by norm_num [Divides, halfNoise, pureBirth]⟩

-- Only the founder `0` has born cells.
lemma lt_one_of_isBorn {i : ℕ} :
    ∀ p : List Bool, IsBorn 1 pureBirth.divisionRate pureBirth.deathRate halfNoise i p → i < 1
  | [], h => h
  | _ :: p, h => lt_one_of_isBorn p h.1

lemma birthTime_halfNoise (i : ℕ) : ∀ p : List Bool,
    birthTime pureBirth.divisionRate pureBirth.deathRate halfNoise i p = p.length * Real.log 2
  | [] => by simp [birthTime]
  | _ :: p => by
      simp only [birthTime, birthTime_halfNoise i p, lifetime_halfNoise, List.length_cons,
        Nat.cast_add, Nat.cast_one]
      ring

/-- The cell `(0, p)` is alive exactly on `[|p| log 2, (|p| + 1) log 2)`. -/
lemma isAlive_halfNoise_iff (c : Cell) (t : ℝ) :
    IsAlive 1 pureBirth.divisionRate pureBirth.deathRate halfNoise t c ↔
      c.1 = 0 ∧ c.2.length * Real.log 2 ≤ t ∧ t < (c.2.length + 1) * Real.log 2 := by
  unfold IsAlive BornBy
  rw [birthTime_halfNoise, lifetime_halfNoise]
  constructor
  · rintro ⟨⟨hb, h1⟩, h2⟩
    exact ⟨by have := lt_one_of_isBorn c.2 hb; omega, h1, by linarith⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨⟨?_, h1⟩, by linarith⟩
    rw [h0]
    exact isBorn_halfNoise c.2

/-- At time `log 2` exactly the two daughters of the founder are alive. -/
lemma isAlive_halfNoise (c : Cell) :
    IsAlive 1 pureBirth.divisionRate pureBirth.deathRate halfNoise (Real.log 2) c ↔
      c.1 = 0 ∧ c.2.length = 1 := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [isAlive_halfNoise_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
  · have a : (c.2.length : ℝ) ≤ 1 := by nlinarith
    have b : (0 : ℝ) < c.2.length := by nlinarith
    have a' : c.2.length ≤ 1 := by exact_mod_cast a
    have b' : 0 < c.2.length := by exact_mod_cast b
    omega
  · rw [h]
    constructor <;> push_cast <;> linarith

lemma aliveSet_halfNoise :
    {c : Cell | IsAlive 1 pureBirth.divisionRate pureBirth.deathRate halfNoise (Real.log 2) c} =
      {(0, [false]), (0, [true])} := by
  ext ⟨i, p⟩
  simp only [Set.mem_ofPred_eq, isAlive_halfNoise, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq]
  rcases p with _ | ⟨a, _ | ⟨_, _⟩⟩
  · simp
  · cases a <;> simp
  · simp

lemma cloneSize_halfNoise (c : Cell) :
    pureBirth.cloneSize halfNoise (Real.log 2) c =
      if c = (0, []) then 2 else if c.1 = 0 ∧ c.2.length = 1 then 1 else 0 := by
  have key : {c' : Cell | IsAlive 1 pureBirth.divisionRate pureBirth.deathRate halfNoise
      (Real.log 2) c' ∧ IsDescendant c c'} =
      {c' : Cell | (c'.1 = 0 ∧ c'.2.length = 1) ∧ c'.1 = c.1 ∧ c.2 <:+ c'.2} := by
    ext c'
    simp only [Set.mem_ofPred_eq, isAlive_halfNoise, IsDescendant]
  rw [BirthDeathParams.cloneSize, key]
  obtain ⟨i, p⟩ := c
  dsimp only
  rcases p with _ | ⟨b, _ | ⟨b', p⟩⟩
  · by_cases hi : i = 0
    · subst hi
      have : {c' : Cell | (c'.1 = 0 ∧ c'.2.length = 1) ∧ c'.1 = 0 ∧ [] <:+ c'.2} =
          {(0, [false]), (0, [true])} := by
        rw [← aliveSet_halfNoise]
        ext c'
        simp only [Set.mem_ofPred_eq, isAlive_halfNoise, List.nil_suffix, and_true]
        tauto
      rw [this, Set.encard_pair (by simp)]
      simp
    · have : {c' : Cell | (c'.1 = 0 ∧ c'.2.length = 1) ∧ c'.1 = i ∧ [] <:+ c'.2} = ∅ := by
        ext c'
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨h0, -⟩, h1, -⟩
        exact hi (h1.symm.trans h0)
      rw [this]
      simp [hi]
  · by_cases hi : i = 0
    · subst hi
      have : {c' : Cell | (c'.1 = 0 ∧ c'.2.length = 1) ∧ c'.1 = 0 ∧ [b] <:+ c'.2} =
          {(0, [b])} := by
        ext ⟨i', q⟩
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨h0, h2⟩, -, h1⟩
          exact ⟨h0, (h1.eq_of_length (by simp [h2])).symm⟩
        · rintro ⟨rfl, rfl⟩
          simp
      rw [this]
      simp
    · have : {c' : Cell | (c'.1 = 0 ∧ c'.2.length = 1) ∧ c'.1 = i ∧ [b] <:+ c'.2} = ∅ := by
        ext c'
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨h0, -⟩, h1, -⟩
        exact hi (h1.symm.trans h0)
      rw [this]
      simp [hi]
  · have : {c' : Cell | (c'.1 = 0 ∧ c'.2.length = 1) ∧ c'.1 = i ∧ b :: b' :: p <:+ c'.2} = ∅ := by
      ext c'
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨-, h2⟩, -, h1⟩
      have := h1.length_le
      simp at this
      omega
    rw [this]
    simp

/-- At time `log 2`, each daughter's single new mutation is carried by exactly one cell:
`S₁(log 2) = 2`. -/
lemma siteFrequencySpectrum_halfNoise_one :
    pureBirth.siteFrequencySpectrum halfNoise (Real.log 2) 1 = 2 := by
  have hf : (fun c : Cell ↦ if c.2 ≠ [] ∧ pureBirth.cloneSize halfNoise (Real.log 2) c =
      ((1 : ℕ) : ℕ∞) then (newMutations halfNoise c : ℝ≥0∞) else 0) =
      fun c ↦ if c = (0, [false]) ∨ c = (0, [true]) then 1 else 0 := by
    funext ⟨i, p⟩
    rw [cloneSize_halfNoise]
    by_cases hi : i = 0
    · subst hi
      rcases p with _ | ⟨b, _ | ⟨b', p⟩⟩
      · simp
      · cases b <;> simp [newMutations, halfNoise]
      · simp
    · simp [hi]
  rw [BirthDeathParams.siteFrequencySpectrum, hf, tsum_eq_sum (s := {(0, [false]), (0, [true])})
    (fun c hc ↦ by simp_all), Finset.sum_pair (by simp)]
  simp only [Prod.mk.injEq, List.cons.injEq, Bool.false_eq_true, and_true, and_false, or_false,
    ↓reduceIte, Bool.true_eq_false, or_true]
  exact one_add_one_eq_two

/-- The founder's count is not summed, so no new mutation is in both cells: `S₂(log 2) = 0`. -/
example : pureBirth.siteFrequencySpectrum halfNoise (Real.log 2) 2 = 0 := by
  rw [BirthDeathParams.siteFrequencySpectrum]
  refine tsum_eq_zero_iff.2 fun ⟨i, p⟩ ↦ ?_
  rw [cloneSize_halfNoise]
  rcases p with _ | ⟨b, _ | ⟨b', p⟩⟩
  · simp
  · by_cases hi : i = 0 <;> simp [hi]
  · simp

-- At time `log 2` the tumour has two cells, so it is alive and reaches size `2`.
lemma population_halfNoise : pureBirth.population halfNoise (Real.log 2) = 2 := by
  rw [BirthDeathParams.population, aliveSet_halfNoise]
  exact Set.encard_pair (by simp)

-- With finitely many cells alive this is the `ℕ`-valued `popSize` of the tumour tree.
example : Domains.Biology.CancerGenomics.BirthDeathTumourTree.popSize 1 pureBirth.divisionRate
    pureBirth.deathRate (Real.log 2) halfNoise = 2 := by
  have hfin : {c : Cell | IsAlive 1 pureBirth.divisionRate pureBirth.deathRate halfNoise
      (Real.log 2) c}.Finite := by
    rw [aliveSet_halfNoise]
    exact Set.toFinite _
  have h := pureBirth.population_eq_popSize hfin
  rw [population_halfNoise] at h
  exact_mod_cast h.symm

-- With finitely many cells alive, `S₁(log 2)` is the `ℕ`-valued `sfsNewCount` of the tumour tree.
example : Domains.Biology.CancerGenomics.BirthDeathTumourTree.sfsNewCount 1 pureBirth.divisionRate
    pureBirth.deathRate (Real.log 2) 1 halfNoise = 2 := by
  have hfin : {c : Cell | IsAlive 1 pureBirth.divisionRate pureBirth.deathRate halfNoise
      (Real.log 2) c}.Finite := by
    rw [aliveSet_halfNoise]
    exact Set.toFinite _
  have h := pureBirth.siteFrequencySpectrum_eq_sfsNewCount le_rfl hfin
  rw [siteFrequencySpectrum_halfNoise_one] at h
  exact_mod_cast h.symm

-- The founder's clone is the `ℕ`-valued `familySize` `2`.
example : Domains.Biology.CancerGenomics.BirthDeathTumourTree.familySize 1 pureBirth.divisionRate
    pureBirth.deathRate (Real.log 2) halfNoise (0, []) = 2 := by
  have h := pureBirth.cloneSize_eq_familySize (ω := halfNoise) (t := Real.log 2) (c := (0, []))
    ((Set.toFinite ({(0, [false]), (0, [true])} : Set Cell)).subset fun c' hc' ↦ by
      rw [← aliveSet_halfNoise]
      exact hc'.1)
  rw [cloneSize_halfNoise] at h
  simp only [↓reduceIte] at h
  exact_mod_cast h.symm

example : halfNoise ∈ Survives 1 pureBirth.divisionRate pureBirth.deathRate (Real.log 2) := by
  rw [← BirthDeathParams.zero_lt_population_iff, population_halfNoise]
  exact two_pos

example : halfNoise ∈ pureBirth.reachesSize 2 :=
  ⟨Real.log 2, (Real.log_pos one_lt_two).le, by exact_mod_cast population_halfNoise⟩

/-- Without deaths the tumour never dies out: at time `t ≥ 0` the cell `(0, falseⁿ)` with
`n = ⌊t / log 2⌋` is alive. -/
example : halfNoise ∈ pureBirth.survivalEvent := by
  intro t ht
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  set n := ⌊t / Real.log 2⌋₊
  refine ⟨(0, List.replicate n false), (isAlive_halfNoise_iff _ t).2 ⟨rfl, ?_, ?_⟩⟩
  · rw [List.length_replicate, ← le_div_iff₀ hl]
    exact Nat.floor_le (div_nonneg ht hl.le)
  · rw [List.length_replicate, ← div_lt_iff₀ hl]
    exact Nat.lt_floor_add_one _

end DomainsTest.Biology.CancerGenomics.TumorBirthDeathMutations
