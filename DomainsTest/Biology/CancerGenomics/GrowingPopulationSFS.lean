/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.GrowingPopulationSFS

/-! Tests for the site frequency spectrum of an exponentially growing population.

Level model: values of `singletonSum` (including the closed form at `n = 2`, `M = 1`) and
Lemma 2.1 at `a = b = 1`.

Noise law: under `mutationNoiseLaw` a mutation clock coordinate is at most `1/2` with
probability `1/2` (not `1`), and a founder receives `1` mutation at birth with probability `0`.

Process: on the noise `ω₀` with rates `b = 1`, `d = 0` and mutation rate `ν = 2`, every cell
lives `log 2`, divides, and its mutation clocks tick every `log 2 / 2`; on `[0, log 2)` the
founder is the only cell alive, and at time `log 2 / 2` its first mutation is the only one that
has arisen, carried by the whole population. On `[log 2, 2 log 2)` its two children are alive,
and at time `3 log 2 / 2` three mutations have arisen: the founder's, carried by both children,
and one of each child, carried by that child alone; one cell drawn from the two then carries
`2` of them in expectation (`5` if the population and family sizes were swapped in
`hypergeometricReal`). On `ω₁` no cell divides, so the founder dies at `log 2` and the tree does
not persist. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

open Domains.Biology.CancerGenomics.BirthDeathTumourTree
open Domains.Biology.CancerGenomics.GrowingPopulationSFS

namespace DomainsTest.Biology.CancerGenomics.GrowingPopulationSFS

/-! ### The level model -/

example : singletonSum 2 0 = 0 := by simp [singletonSum]

example : singletonSum 2 1 = 1 / 3 := by norm_num [singletonSum]

example : singletonSum 1 1 = 1 / 2 := by norm_num [singletonSum]

example : singletonSum 2 2 = 2 / 3 := by
  rw [singletonSum, Finset.sum_Icc_succ_top (by norm_num), Finset.Icc_self,
    Finset.sum_singleton]
  norm_num

-- The closed form of `singletonSum_eq` at `n = 2`, `M = 1` gives the value `1 / 3` above.
example : (2 : ℝ) * ((harmonic (2 + 1) : ℝ) - harmonic 2) - (2 - 1) + 2 * (2 - 1) / (2 + 1) =
    1 / 3 := by
  norm_num [harmonic, Finset.sum_range_succ]

-- Lemma 2.1 at `a = b = 1`.
example : ∫ x in (0 : ℝ)..1, x ^ 1 * (1 - x) ^ 1 = 1 / 6 := by
  rw [integral_pow_mul_one_sub_pow]
  norm_num [Nat.factorial]

/-! ### The process -/

example : IsProbabilityMeasure mutationNoiseLaw := inferInstance

-- A clock coordinate of `mutationNoiseLaw` is uniform on `[0, 1]`: it is at most `1/2` with
-- probability `1/2`.
theorem mutationNoiseLaw_clock_le_half :
    mutationNoiseLaw {ω : MutationNoise | (ω.2 ((0, []), 0) : ℝ) ≤ 1 / 2} =
      ENNReal.ofReal (1 / 2) := by
  have hset : {ω : MutationNoise | (ω.2 ((0, []), 0) : ℝ) ≤ 1 / 2} =
      (Set.univ : Set Noise) ×ˢ ((fun c : ClockNoise ↦ c ((0, []), 0)) ⁻¹'
        Set.Iic (⟨1 / 2, by norm_num, by norm_num⟩ : I)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and, Set.mem_preimage,
      Set.mem_Iic]
    exact Iff.rfl
  rw [hset, mutationNoiseLaw, Measure.prod_prod, measure_univ, one_mul,
    ← Measure.map_apply (measurable_pi_apply _) measurableSet_Iic, Measure.infinitePi_map_eval,
    unitInterval.volume_Iic]

-- That probability is not `1`.
example : mutationNoiseLaw {ω : MutationNoise | (ω.2 ((0, []), 0) : ℝ) ≤ 1 / 2} ≠ 1 := by
  rw [mutationNoiseLaw_clock_le_half, Ne, ENNReal.ofReal_eq_one]
  norm_num

-- Under `mutationNoiseLaw` (built on `noiseLaw 0`) the founder receives `1` mutation at birth
-- with probability `0`.
theorem mutationNoiseLaw_birthMutation_eq_one :
    mutationNoiseLaw {ω : MutationNoise | (ω.1 (0, [])).2.2 = 1} = 0 := by
  have hset : {ω : MutationNoise | (ω.1 (0, [])).2.2 = 1} =
      ((fun ω₁ : Noise ↦ ω₁ (0, [])) ⁻¹'
        ((Set.univ : Set I) ×ˢ ((Set.univ : Set I) ×ˢ ({1} : Set ℕ)))) ×ˢ
        (Set.univ : Set ClockNoise) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_preimage, Set.mem_univ,
      Set.mem_singleton_iff, true_and, and_true]
  rw [hset, mutationNoiseLaw, Measure.prod_prod, measure_univ, mul_one,
    ← Measure.map_apply (measurable_pi_apply (0, []) : Measurable fun ω₁ : Noise ↦ ω₁ (0, []))
      (MeasurableSet.univ.prod (MeasurableSet.univ.prod (measurableSet_singleton 1))),
    noiseLaw, Measure.infinitePi_map_eval, cellLaw, Measure.prod_prod, Measure.prod_prod,
    ProbabilityTheory.poissonMeasure_singleton]
  simp

/-- The noise in which every potential cell has clock coordinate `1/2`, division coordinate `0`
and no new mutations at birth, and every mutation clock coordinate is `1/2`. -/
noncomputable def ω₀ : MutationNoise :=
  (fun _ ↦ (⟨1 / 2, by norm_num, by norm_num⟩, 0, 0), fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩)

/-- The noise `ω₀` with division coordinate `1`: no potential cell divides. -/
noncomputable def ω₁ : MutationNoise :=
  (fun _ ↦ (⟨1 / 2, by norm_num, by norm_num⟩, 1, 0), fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩)

theorem log_two_pos' : 0 < Real.log 2 := Real.log_pos one_lt_two

theorem lifetime_ω₀ (c : Cell) : lifetime 1 0 ω₀.1 c = Real.log 2 := by
  simp [lifetime, ω₀, Real.log_inv]

theorem lifetime_ω₁ (c : Cell) : lifetime 1 0 ω₁.1 c = Real.log 2 := by
  simp [lifetime, ω₁, Real.log_inv]

theorem birthTime_ω₀ (i : ℕ) (p : List Bool) :
    birthTime 1 0 ω₀.1 i p = p.length * Real.log 2 := by
  induction p with
  | nil => simp [birthTime]
  | cons x p ih =>
    simp only [birthTime, ih, lifetime_ω₀, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

theorem isBorn_ω₀ (i : ℕ) (p : List Bool) : IsBorn 1 1 0 ω₀.1 i p ↔ i < 1 := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    simp only [IsBorn, ih]
    simp [Divides, ω₀]

theorem isBorn_ω₁ (i : ℕ) (p : List Bool) : IsBorn 1 1 0 ω₁.1 i p ↔ i < 1 ∧ p = [] := by
  induction p with
  | nil => simp [IsBorn]
  | cons x p ih => simp [IsBorn, Divides, ω₁]

theorem mutationTime_ω₀ (c : Cell) (j : ℕ) :
    mutationTime 1 0 2 ω₀ c j = c.2.length * Real.log 2 + (j + 1) * (Real.log 2 / 2) := by
  rw [mutationTime, birthTime_ω₀]
  simp [ω₀, Real.log_inv, Finset.sum_const, Finset.card_range]

/-- On `[0, log 2)` the founder is the only cell alive. -/
theorem isAlive_ω₀ {t : ℝ} (ht₀ : 0 ≤ t) (ht : t < Real.log 2) (c : Cell) :
    IsAlive 1 1 0 ω₀.1 t c ↔ c = (0, []) := by
  obtain ⟨i, p⟩ := c
  simp only [IsAlive, BornBy, isBorn_ω₀, birthTime_ω₀, lifetime_ω₀, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hi, hle⟩, -⟩
    have hl : (p.length : ℝ) < 1 := by
      by_contra h
      push Not at h
      nlinarith [log_two_pos']
    refine ⟨by omega, List.length_eq_zero_iff.mp (by exact_mod_cast (Nat.lt_one_iff.mp
      (by exact_mod_cast hl)))⟩
  · rintro ⟨rfl, rfl⟩
    simp only [List.length_nil, Nat.cast_zero, zero_mul, zero_add]
    exact ⟨⟨zero_lt_one, ht₀⟩, ht⟩

theorem popSize_ω₀ {t : ℝ} (ht₀ : 0 ≤ t) (ht : t < Real.log 2) :
    popSize 1 1 0 t ω₀.1 = 1 := by
  have h : {c | IsAlive 1 1 0 ω₀.1 t c} = {((0, []) : Cell)} := by
    ext c
    exact isAlive_ω₀ ht₀ ht c
  rw [popSize, h, Set.ncard_singleton]

theorem familySize_ω₀ {t : ℝ} (ht₀ : 0 ≤ t) (ht : t < Real.log 2) :
    familySize 1 1 0 t ω₀.1 (0, []) = 1 := by
  have h : {c' | IsAlive 1 1 0 ω₀.1 t c' ∧ IsDescendant (0, []) c'} = {((0, []) : Cell)} := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, isAlive_ω₀ ht₀ ht]
    constructor
    · exact fun h ↦ h.1
    · rintro rfl
      exact ⟨rfl, rfl, List.nil_suffix⟩
  rw [familySize, h, Set.ncard_singleton]

/-- At time `log 2 / 2` the founder's first mutation is the only one that has arisen. -/
theorem mutatedBy_ω₀ (cj : Cell × ℕ) :
    MutatedBy 1 1 0 2 (Real.log 2 / 2) ω₀ cj ↔ cj = ((0, []), 0) := by
  obtain ⟨⟨i, p⟩, j⟩ := cj
  have hL := log_two_pos'
  simp only [MutatedBy, isBorn_ω₀, mutationTime_ω₀, birthTime_ω₀, lifetime_ω₀, Prod.mk.injEq]
  constructor
  · rintro ⟨hi, hle, -⟩
    have hp : (p.length : ℝ) < 1 := by
      by_contra h
      push Not at h
      nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have hj : (j : ℝ) < 1 := by
      by_contra h
      push Not at h
      nlinarith [(Nat.cast_nonneg p.length : (0 : ℝ) ≤ p.length)]
    have hp' : p.length = 0 := Nat.lt_one_iff.mp (by exact_mod_cast hp)
    exact ⟨⟨by omega, List.length_eq_zero_iff.mp hp'⟩, Nat.lt_one_iff.mp (by exact_mod_cast hj)⟩
  · rintro ⟨⟨rfl, rfl⟩, rfl⟩
    simp only [List.length_nil, Nat.cast_zero, zero_mul, zero_add, one_mul]
    exact ⟨zero_lt_one, le_rfl, by linarith⟩

-- The founder's first mutation arises at time `log 2 / 2` (it has arisen by then); its second
-- one would arise at `log 2`, the end of the founder's life, so it never arises.
example : MutatedBy 1 1 0 2 (Real.log 2 / 2) ω₀ ((0, []), 0) := (mutatedBy_ω₀ _).2 rfl

example : ¬ MutatedBy 1 1 0 2 (Real.log 2 / 2) ω₀ ((0, []), 1) := by
  rw [mutatedBy_ω₀]
  simp

theorem mutatedBy_above_ω₀ {x : ℝ} (cj : Cell × ℕ) :
    (MutatedBy 1 1 0 2 (Real.log 2 / 2) ω₀ cj ∧
        x * (popSize 1 1 0 (Real.log 2 / 2) ω₀.1 : ℝ) <
          familySize 1 1 0 (Real.log 2 / 2) ω₀.1 cj.1) ↔
      cj = ((0, []), 0) ∧ x < 1 := by
  have hL := log_two_pos'
  have h₀ : (0 : ℝ) ≤ Real.log 2 / 2 := by positivity
  have h₁ : Real.log 2 / 2 < Real.log 2 := by linarith
  rw [mutatedBy_ω₀, popSize_ω₀ h₀ h₁]
  constructor
  · rintro ⟨rfl, h⟩
    rw [familySize_ω₀ h₀ h₁] at h
    exact ⟨rfl, by simpa using h⟩
  · rintro ⟨rfl, h⟩
    rw [familySize_ω₀ h₀ h₁]
    exact ⟨rfl, by simpa using h⟩

-- At time `log 2 / 2` one mutation is carried by more than half of the cells, and none by more
-- than all of them.
example : aboveCount 1 1 0 2 (Real.log 2 / 2) (1 / 2) ω₀ = 1 := by
  have h : {cj : Cell × ℕ | MutatedBy 1 1 0 2 (Real.log 2 / 2) ω₀ cj ∧
      (1 / 2 : ℝ) * (popSize 1 1 0 (Real.log 2 / 2) ω₀.1 : ℝ) <
        familySize 1 1 0 (Real.log 2 / 2) ω₀.1 cj.1} = {((0, []), 0)} := by
    ext cj
    rw [Set.mem_ofPred_eq, mutatedBy_above_ω₀]
    norm_num
  rw [aboveCount, h]
  simp [Set.indicator_apply, tsum_ite_eq]

example : aboveCount 1 1 0 2 (Real.log 2 / 2) 1 ω₀ = 0 := by
  have h : {cj : Cell × ℕ | MutatedBy 1 1 0 2 (Real.log 2 / 2) ω₀ cj ∧
      (1 : ℝ) * (popSize 1 1 0 (Real.log 2 / 2) ω₀.1 : ℝ) <
        familySize 1 1 0 (Real.log 2 / 2) ω₀.1 cj.1} = ∅ := by
    ext cj
    rw [Set.mem_ofPred_eq, mutatedBy_above_ω₀]
    simp
  rw [aboveCount, h]
  simp

theorem sampleCount_ω₀ (m : ℕ) :
    sampleCount 1 1 0 2 (Real.log 2 / 2) 1 m ω₀ =
      ENNReal.ofReal (hypergeometricReal 1 1 1 m) := by
  have hL := log_two_pos'
  have h₀ : (0 : ℝ) ≤ Real.log 2 / 2 := by positivity
  have h₁ : Real.log 2 / 2 < Real.log 2 := by linarith
  have h : {cj : Cell × ℕ | MutatedBy 1 1 0 2 (Real.log 2 / 2) ω₀ cj} = {((0, []), 0)} := by
    ext cj
    exact mutatedBy_ω₀ cj
  rw [sampleCount, h, tsum_eq_single ((0, []), 0) fun cj hcj ↦ by
    simp [hcj]]
  simp [popSize_ω₀ h₀ h₁, familySize_ω₀ h₀ h₁]

-- A sample of the one cell alive at time `log 2 / 2` carries the founder's mutation exactly
-- once, never zero times.
example : sampleCount 1 1 0 2 (Real.log 2 / 2) 1 1 ω₀ = 1 := by
  rw [sampleCount_ω₀]
  norm_num [hypergeometricReal]

example : sampleCount 1 1 0 2 (Real.log 2 / 2) 1 0 ω₀ = 0 := by
  rw [sampleCount_ω₀]
  norm_num [hypergeometricReal]

/-- On `[k log 2, (k + 1) log 2)` the cells of `ω₀` alive are those of generation `k`. -/
theorem isAlive_ω₀_iff {k : ℕ} {t : ℝ} (h₁ : k * Real.log 2 ≤ t)
    (h₂ : t < (k + 1) * Real.log 2) (i : ℕ) (p : List Bool) :
    IsAlive 1 1 0 ω₀.1 t (i, p) ↔ i = 0 ∧ p.length = k := by
  have hL := log_two_pos'
  simp only [IsAlive, BornBy, isBorn_ω₀, birthTime_ω₀, lifetime_ω₀]
  constructor
  · rintro ⟨⟨hi, hle⟩, hlt⟩
    have a : (p.length : ℝ) < k + 1 := by
      by_contra h
      push Not at h
      nlinarith
    have b : (k : ℝ) < p.length + 1 := by
      by_contra h
      push Not at h
      nlinarith
    have a' : p.length < k + 1 := by exact_mod_cast a
    have b' : k < p.length + 1 := by exact_mod_cast b
    exact ⟨by omega, by omega⟩
  · rintro ⟨rfl, hk⟩
    rw [hk]
    exact ⟨⟨zero_lt_one, h₁⟩, by linarith⟩

theorem popSize_ω₀_two {t : ℝ} (h₁ : Real.log 2 ≤ t) (h₂ : t < 2 * Real.log 2) :
    popSize 1 1 0 t ω₀.1 = 2 := by
  have h : {c | IsAlive 1 1 0 ω₀.1 t c} = {((0, [false]) : Cell), (0, [true])} := by
    ext ⟨i, p⟩
    rw [Set.mem_ofPred_eq, isAlive_ω₀_iff (k := 1) (by simpa using h₁) (by norm_num; linarith)]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, hp⟩
      obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hp
      cases b <;> simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  rw [popSize, h, Set.ncard_pair (by simp)]

theorem familySize_ω₀_founder {t : ℝ} (h₁ : Real.log 2 ≤ t) (h₂ : t < 2 * Real.log 2) :
    familySize 1 1 0 t ω₀.1 (0, []) = 2 := by
  have h : {c' | IsAlive 1 1 0 ω₀.1 t c' ∧ IsDescendant (0, []) c'} =
      {((0, [false]) : Cell), (0, [true])} := by
    ext ⟨i, p⟩
    rw [Set.mem_ofPred_eq, isAlive_ω₀_iff (k := 1) (by simpa using h₁) (by norm_num; linarith)]
    simp only [IsDescendant, List.nil_suffix, and_true, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, hp⟩, -⟩
      obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hp
      cases b <;> simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  rw [familySize, h, Set.ncard_pair (by simp)]

theorem familySize_ω₀_child {t : ℝ} (h₁ : Real.log 2 ≤ t) (h₂ : t < 2 * Real.log 2) (b : Bool) :
    familySize 1 1 0 t ω₀.1 (0, [b]) = 1 := by
  have h : {c' | IsAlive 1 1 0 ω₀.1 t c' ∧ IsDescendant (0, [b]) c'} = {((0, [b]) : Cell)} := by
    ext ⟨i, p⟩
    rw [Set.mem_ofPred_eq, isAlive_ω₀_iff (k := 1) (by simpa using h₁) (by norm_num; linarith)]
    simp only [IsDescendant, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, hp⟩, -, hs⟩
      exact ⟨rfl, (hs.eq_of_length (by simpa using hp.symm)).symm⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨rfl, rfl⟩, rfl, List.suffix_refl _⟩
  rw [familySize, h, Set.ncard_singleton]

/-- At time `3 log 2 / 2` three mutations have arisen: the founder's first one and the first one
of each child. -/
theorem mutatedBy_ω₀_three (cj : Cell × ℕ) :
    MutatedBy 1 1 0 2 (3 / 2 * Real.log 2) ω₀ cj ↔
      cj = ((0, []), 0) ∨ cj = ((0, [false]), 0) ∨ cj = ((0, [true]), 0) := by
  obtain ⟨⟨i, p⟩, j⟩ := cj
  have hL := log_two_pos'
  simp only [MutatedBy, isBorn_ω₀, mutationTime_ω₀, birthTime_ω₀, lifetime_ω₀, Prod.mk.injEq]
  constructor
  · rintro ⟨hi, hle, hlt⟩
    have hj : (j : ℝ) < 1 := by nlinarith
    obtain rfl : j = 0 := Nat.lt_one_iff.mp (by exact_mod_cast hj)
    push_cast at hle
    have hp : (p.length : ℝ) < 2 := by
      by_contra h
      push Not at h
      nlinarith
    have hp' : p.length < 2 := by exact_mod_cast hp
    obtain rfl : i = 0 := by omega
    rcases p with _ | ⟨b, _ | ⟨b', p⟩⟩
    · simp
    · cases b <;> simp
    · simp at hp'
  · rintro (⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) <;>
      exact ⟨zero_lt_one, (by norm_num; linarith), (by norm_num; linarith)⟩

theorem sampleCount_ω₀_three (m : ℕ) :
    sampleCount 1 1 0 2 (3 / 2 * Real.log 2) 1 m ω₀ =
      ENNReal.ofReal (hypergeometricReal 2 2 1 m) +
        (ENNReal.ofReal (hypergeometricReal 2 1 1 m) +
          ENNReal.ofReal (hypergeometricReal 2 1 1 m)) := by
  have hL := log_two_pos'
  have h₁ : Real.log 2 ≤ 3 / 2 * Real.log 2 := by linarith
  have h₂ : 3 / 2 * Real.log 2 < 2 * Real.log 2 := by linarith
  rw [sampleCount, tsum_eq_sum (s := {((0, []), 0), ((0, [false]), 0), ((0, [true]), 0)})
    fun cj hcj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcj
      exact Set.indicator_of_notMem (fun h ↦ hcj ((mutatedBy_ω₀_three cj).1 h)) _]
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
    Set.indicator_of_mem ((mutatedBy_ω₀_three _).2 (Or.inl rfl)),
    Set.indicator_of_mem ((mutatedBy_ω₀_three _).2 (Or.inr (Or.inl rfl))),
    Set.indicator_of_mem ((mutatedBy_ω₀_three _).2 (Or.inr (Or.inr rfl)))]
  simp only [popSize_ω₀_two h₁ h₂, familySize_ω₀_founder h₁ h₂, familySize_ω₀_child h₁ h₂]

-- One cell drawn from the two alive at time `3 log 2 / 2` carries the founder's mutation for
-- sure and each child's mutation with probability `1/2`: `2` mutations in expectation (with the
-- population and family sizes swapped, `hypergeometricReal 1 2 1 1 = 2` would give `5`).
example : sampleCount 1 1 0 2 (3 / 2 * Real.log 2) 1 1 ω₀ = 2 := by
  rw [sampleCount_ω₀_three, ← ENNReal.ofReal_add (hypergeometricReal_nonneg _ _ _ _)
      (hypergeometricReal_nonneg _ _ _ _),
    ← ENNReal.ofReal_add (hypergeometricReal_nonneg _ _ _ _)
      (add_nonneg (hypergeometricReal_nonneg _ _ _ _) (hypergeometricReal_nonneg _ _ _ _))]
  norm_num [hypergeometricReal]

-- It carries none of the three exactly when it misses the other child's mutation: `1` in
-- expectation, not `0`.
example : sampleCount 1 1 0 2 (3 / 2 * Real.log 2) 1 0 ω₀ = 1 := by
  rw [sampleCount_ω₀_three, ← ENNReal.ofReal_add (hypergeometricReal_nonneg _ _ _ _)
      (hypergeometricReal_nonneg _ _ _ _),
    ← ENNReal.ofReal_add (hypergeometricReal_nonneg _ _ _ _)
      (add_nonneg (hypergeometricReal_nonneg _ _ _ _) (hypergeometricReal_nonneg _ _ _ _))]
  norm_num [hypergeometricReal]

/-- On `ω₀` the cell `(0, false, …, false)` of generation `⌊t / log 2⌋` is alive at time `t`. -/
theorem isAlive_replicate_ω₀ {t : ℝ} (ht : 0 ≤ t) :
    IsAlive 1 1 0 ω₀.1 t (0, List.replicate ⌊t / Real.log 2⌋₊ false) := by
  have hL := log_two_pos'
  have h1 := Nat.floor_le (div_nonneg ht hL.le)
  have h2 := Nat.lt_floor_add_one (t / Real.log 2)
  refine ⟨⟨(isBorn_ω₀ _ _).2 zero_lt_one, ?_⟩, ?_⟩
  · rw [birthTime_ω₀, List.length_replicate]
    rwa [le_div_iff₀ hL] at h1
  · rw [birthTime_ω₀, lifetime_ω₀, List.length_replicate]
    rw [div_lt_iff₀ hL] at h2
    linarith

example : ω₀.1 ∈ Persists 1 1 0 := fun _ ht ↦ ⟨_, isAlive_replicate_ω₀ ht⟩

theorem not_isAlive_ω₁ (c : Cell) : ¬ IsAlive 1 1 0 ω₁.1 (Real.log 2) c := by
  obtain ⟨i, p⟩ := c
  rintro ⟨⟨hb, -⟩, hlt⟩
  obtain ⟨-, rfl⟩ := (isBorn_ω₁ i p).1 hb
  simp [birthTime, lifetime_ω₁] at hlt

example : ω₁.1 ∉ Persists 1 1 0 := fun h ↦ by
  obtain ⟨c, hc⟩ := h (Real.log 2) log_two_pos'.le
  exact not_isAlive_ω₁ c hc

-- At time `0` the founder of `ω₀` has an infinite line of descent; that of `ω₁` does not.
example : immortalCount 1 1 0 0 ω₀.1 = 1 := by
  have h : {c | IsAlive 1 1 0 ω₀.1 0 c ∧
      ∀ s, 0 ≤ s → ∃ c', IsDescendant c c' ∧ IsAlive 1 1 0 ω₀.1 s c'} = {((0, []) : Cell)} := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, isAlive_ω₀ le_rfl log_two_pos']
    constructor
    · exact fun h ↦ h.1
    · rintro rfl
      exact ⟨rfl, fun s hs ↦ ⟨(0, List.replicate ⌊s / Real.log 2⌋₊ false),
        ⟨rfl, List.nil_suffix⟩, isAlive_replicate_ω₀ hs⟩⟩
  rw [immortalCount, h, Set.ncard_singleton]

example : immortalCount 1 1 0 0 ω₁.1 = 0 := by
  have h : {c | IsAlive 1 1 0 ω₁.1 0 c ∧
      ∀ s, 0 ≤ s → ∃ c', IsDescendant c c' ∧ IsAlive 1 1 0 ω₁.1 s c'} = ∅ := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hs
    obtain ⟨c', -, hc'⟩ := hs (Real.log 2) log_two_pos'.le
    exact not_isAlive_ω₁ c' hc'
  rw [immortalCount, h, Set.ncard_empty]

end DomainsTest.Biology.CancerGenomics.GrowingPopulationSFS
