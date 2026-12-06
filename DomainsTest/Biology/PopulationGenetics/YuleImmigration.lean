/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.YuleImmigration
public import MathlibExt.Probability.BranchingProcess.LinearBirthDeath
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Tests for the Yule process with immigration

Non-vacuity: for every `θ > 0`, the coordinates of a product of exponential laws, of rate `θ` for
the interarrival times and of rate `j + 1` for the holding times `E k j`, drive a Yule process with
immigration; their immigrants arrive as a Poisson process of rate `θ`. The exponential law of rate
`0` is the zero measure, so the model needs `θ > 0`.

On the outcome where every interarrival and holding time is `1`, family `k` is founded at time
`k + 1` and has its `j`-th birth at `k + 1 + j`. In the window `(1/2, 3/2)` only family `0` is
observable, by its founding at time `1`; no family is observable in `(0, 1/2)`. At time `5/2`
family `0` has two members, family `1` one and the later families none, so one family has one
member and one family has two.

Kendall's law of the linear birth–death process with birth rate `1` and death rate `0` is the
geometric law `e^{-s} (1 - e^{-s})^j` of `j + 1` members at age `s`. Fisher's sampling times
start at `0`, and the sample sizes are recovered from them.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace DomainsTest.Biology.PopulationGenetics.YuleImmigration

open Domains.Biology.PopulationGenetics.YuleImmigration

/-! ### Non-vacuity -/

/-- The laws of the driving variables: exponential of rate `θ` for the interarrival time `i`
(`.inl i`), and of rate `j + 1` for the holding time `E k j` (`.inr (k, j)`). -/
noncomputable def drivingLaw (θ : ℝ≥0) : ℕ ⊕ ℕ × ℕ → Measure ℝ
  | .inl _ => expMeasure θ
  | .inr kj => expMeasure (kj.2 + 1)

lemma isProbabilityMeasure_drivingLaw {θ : ℝ≥0} (hθ : 0 < θ) (x : ℕ ⊕ ℕ × ℕ) :
    IsProbabilityMeasure (drivingLaw θ x) := by
  cases x with
  | inl i => exact isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hθ)
  | inr kj => exact isProbabilityMeasure_expMeasure (by positivity)

/-- The product of the driving laws, a probability measure on `ℕ ⊕ ℕ × ℕ → ℝ`. -/
noncomputable def drivingMeasure (θ : ℝ≥0) (hθ : 0 < θ) : Measure (ℕ ⊕ ℕ × ℕ → ℝ) :=
  haveI := isProbabilityMeasure_drivingLaw hθ
  Measure.infinitePi (drivingLaw θ)

/-- The interarrival times: the `.inl` coordinates. -/
def interarrival (i : ℕ) (ω : ℕ ⊕ ℕ × ℕ → ℝ) : ℝ := ω (.inl i)

/-- The holding times: the `.inr` coordinates. -/
def holding (k j : ℕ) (ω : ℕ ⊕ ℕ × ℕ → ℝ) : ℝ := ω (.inr (k, j))

/-- **Non-vacuity.** The coordinates of the product of exponential laws drive a Yule process
with immigration of rate `θ`, for every `θ > 0`. -/
theorem isYuleImmigration_coord {θ : ℝ≥0} (hθ : 0 < θ) :
    IsYuleImmigration θ interarrival holding (drivingMeasure θ hθ) := by
  have := isProbabilityMeasure_drivingLaw hθ
  refine ⟨fun i => ⟨(measurable_pi_apply (Sum.inl i)).aemeasurable, ?_⟩,
    fun k j => ⟨(measurable_pi_apply (Sum.inr (k, j))).aemeasurable, ?_⟩, ?_⟩
  · exact Measure.infinitePi_map_eval (drivingLaw θ) (.inl i)
  · exact Measure.infinitePi_map_eval (drivingLaw θ) (.inr (k, j))
  · have h : Sum.elim interarrival (Function.uncurry holding) =
        fun (x : ℕ ⊕ ℕ × ℕ) (ω : ℕ ⊕ ℕ × ℕ → ℝ) => id (ω x) := by
      funext x ω
      cases x <;> rfl
    rw [h]
    exact iIndepFun_infinitePi (P := drivingLaw θ) (fun _ => measurable_id)

/-- The witness lives on a probability space. -/
example {θ : ℝ≥0} (hθ : 0 < θ) : IsProbabilityMeasure (drivingMeasure θ hθ) :=
  (isYuleImmigration_coord hθ).isProbabilityMeasure hθ

/-- The immigrants of the witness arrive as a Poisson process of rate `θ`. -/
example {θ : ℝ≥0} (hθ : 0 < θ) :
    IsPoissonProcess (PoissonProcess.count interarrival) θ (drivingMeasure θ hθ) :=
  (isYuleImmigration_coord hθ).isPoissonProcess_count hθ

/-- The exponential law of rate `0` is the zero measure, which is why the model needs `0 < θ`. -/
example : expMeasure 0 = 0 := by
  have h : gammaPDF 1 0 = 0 := by
    funext x
    simp [gammaPDF, gammaPDFReal]
  rw [expMeasure, gammaMeasure, h, withDensity_zero]

/-! ### Births, sizes and counts on an outcome with unit times -/

/-- Every interarrival and holding time is `1`. -/
def unitOutcome : ℕ ⊕ ℕ × ℕ → ℝ := fun _ => 1

lemma birthTime_unitOutcome (k j : ℕ) :
    birthTime interarrival holding k j unitOutcome = k + 1 + j := by
  simp [birthTime, PoissonProcess.arrivalTime, interarrival, holding, unitOutcome]

/-- Family `0` is observable in `(1/2, 3/2)`, by its founding at time `1`. -/
example : IsObservable interarrival holding 0 (1 / 2) (3 / 2) unitOutcome :=
  isObservable_of_mem (by norm_num [PoissonProcess.arrivalTime, interarrival, unitOutcome])

/-- Only family `0` is observable in `(1/2, 3/2)`. -/
example : observableCount interarrival holding (1 / 2) (3 / 2) unitOutcome = 1 := by
  have h : {k | IsObservable interarrival holding k (1 / 2) (3 / 2) unitOutcome} = {0} := by
    ext k
    simp only [IsObservable, birthTime_unitOutcome, mem_Ioo, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨j, -, hj⟩
      have hk : (k : ℝ) < 1 := by
        have : (0 : ℝ) ≤ j := j.cast_nonneg
        linarith
      exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast hk)
    · rintro rfl
      exact ⟨0, by norm_num⟩
  rw [observableCount, h, ncard_singleton]

/-- No family is observable in `(0, 1/2)`: the first founding is at time `1`. -/
example : observableCount interarrival holding 0 (1 / 2) unitOutcome = 0 := by
  have h : {k | IsObservable interarrival holding k 0 (1 / 2) unitOutcome} = ∅ := by
    ext k
    simp only [IsObservable, birthTime_unitOutcome, mem_Ioo, mem_ofPred_eq, mem_empty_iff_false,
      iff_false, not_exists, not_and]
    intro j _
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    have : (0 : ℝ) ≤ j := j.cast_nonneg
    linarith
  rw [observableCount, h, ncard_empty]

lemma familySize_unitOutcome (k : ℕ) :
    familySize interarrival holding k (5 / 2) unitOutcome = if k = 0 then 2 else
      if k = 1 then 1 else 0 := by
  have hset : {j | birthTime interarrival holding k j unitOutcome ≤ 5 / 2} =
      {j | k + 1 + j ≤ 2} := by
    ext j
    simp only [birthTime_unitOutcome, mem_ofPred_eq]
    constructor
    · intro h
      have : ((k + 1 + j : ℕ) : ℝ) < 3 := by push_cast; linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    · intro h
      have : ((k + 1 + j : ℕ) : ℝ) ≤ 2 := by exact_mod_cast h
      push_cast at this
      linarith
  rw [familySize, hset]
  rcases k with _ | _ | k
  · have : {j : ℕ | 0 + 1 + j ≤ 2} = {0, 1} := by
      ext j
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      omega
    rw [this, ncard_pair (by decide)]
    rfl
  · have : {j : ℕ | 0 + 1 + 1 + j ≤ 2} = {0} := by
      ext j
      simp only [mem_ofPred_eq, mem_singleton_iff]
      omega
    rw [this, ncard_singleton]
    rfl
  · have : {j : ℕ | k + 1 + 1 + 1 + j ≤ 2} = ∅ := by
      ext j
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      omega
    rw [this, ncard_empty]
    simp

/-- At time `5/2`, family `0` has two members (born at times `1` and `2`). -/
example : familySize interarrival holding 0 (5 / 2) unitOutcome = 2 := by
  rw [familySize_unitOutcome]
  rfl

/-- At time `5/2`, exactly one family, family `1`, has one member. -/
example : sizeCount interarrival holding 1 (5 / 2) unitOutcome = 1 := by
  have h : {k | familySize interarrival holding k (5 / 2) unitOutcome = 1} = {1} := by
    ext k
    rcases k with _ | _ | k <;> simp [familySize_unitOutcome]
  rw [sizeCount, h, ncard_singleton]

/-- At time `5/2`, exactly one family, family `0`, has two members. -/
example : sizeCount interarrival holding 2 (5 / 2) unitOutcome = 1 := by
  have h : {k | familySize interarrival holding k (5 / 2) unitOutcome = 2} = {0} := by
    ext k
    rcases k with _ | _ | k <;> simp [familySize_unitOutcome]
  rw [sizeCount, h, ncard_singleton]

/-! ### Kendall's law with birth rate `1` and death rate `0` -/

/-- No family is empty at any age. -/
example (s : ℝ) : MathlibExt.Probability.LinearBirthDeath.prob 1 0 s 0 = 0 := by
  simp [MathlibExt.Probability.LinearBirthDeath.prob,
    MathlibExt.Probability.LinearBirthDeath.extinctionProb]

/-- A family of age `s` has `j + 1` members with probability `e^{-s} (1 - e^{-s})^j`. -/
example (s : ℝ) (j : ℕ) : MathlibExt.Probability.LinearBirthDeath.prob 1 0 s (j + 1) =
    Real.exp (-s) * (1 - Real.exp (-s)) ^ j := by
  have he : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
  have hratio : (Real.exp s - 1) / Real.exp s = 1 - Real.exp (-s) := by
    rw [Real.exp_neg]
    field_simp
  simp [MathlibExt.Probability.LinearBirthDeath.prob,
    MathlibExt.Probability.LinearBirthDeath.extinctionProb,
    MathlibExt.Probability.LinearBirthDeath.geomRatio, hratio]

/-! ### Fisher's sampling times -/

/-- With `θ = 2` and samples of size `3`, `e^{t_1} = 5 / 2`: the expected population
`2 (e^{t_1} - 1)` is the first sample size. -/
example : Real.exp (fisherTime 2 (fun _ => 3) 1) = 5 / 2 := by
  have h := mul_exp_fisherTime_sub_one (θ := 2) (by norm_num) (fun _ => 3) 1
  norm_num at h
  linarith

/-- The `i`-th window `(t_i, t_{i + 1})` has `e^{t_{i + 1}} - e^{t_i} + 1 = (θ + n i) / θ`, so
the mean `θ log (e^{t_{i + 1}} - e^{t_i} + 1)` of part 1 of
`WantedExt.Biology.PopulationGenetics.YuleImmigrationWanted.hasLaw_observableCount` is the mean
`θ log ((θ + n i) / θ)` of its part 3. -/
example {θ : ℝ} (hθ : 0 < θ) (n : ℕ → ℕ) (i : ℕ) :
    Real.exp (fisherTime θ n (i + 1)) - Real.exp (fisherTime θ n i) + 1 = (θ + n i) / θ := by
  rw [exp_fisherTime_succ_sub hθ]
  field_simp
  ring

end DomainsTest.Biology.PopulationGenetics.YuleImmigration
