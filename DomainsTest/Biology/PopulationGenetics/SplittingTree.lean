/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.SplittingTree
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import MathlibExt.Analysis.LaplaceTransform.BasicProperties

/-!
# Tests for splitting trees with neutral Poissonian mutations

* The law of the tree is a probability measure, for every lifetime law and positive rates.
* Non-vacuity of `IsScaleFunction`: for the Yule tree (infinite lifetimes, `Λ = b δ_∞`), the
  Laplace exponent is `ψ(x) = x - b` and `W(t) = e^{b t}` is its scale function.
* The clonal scale function starts at `W 0`; for the Yule tree it is
  `(b e^{(b - ν) x} - ν) / (b - ν)`, the scale function of the linear birth–death process with
  death rate `ν`.
* `sample`: every individual lives forever, bears children at ages `2, 3, …` and mutates at ages
  `1, 2, …`. At time `0` the ancestor is the only individual alive, it carries the ancestral
  allele and there is no derived allele; at time `2` it carries the allele of its second mutation.
* `sample2`: births at ages `5/2, 7/2, …`, mutations at ages `1, 2, …`. The first child is born at
  `5/2` and alive at `3`, where it carries its mother's allele at its birth age (her second
  mutation's) while the ancestor carries that of her third: `N_3 = 2`, `Z_0(3) = 0`,
  `A_θ(1, 3) = 2`; at `11/4` both carry the same allele: `A_θ(2, 11/4) = 1`.
* `sample3`: lifetimes `1`, births at ages `2, 4, …`. The ancestor is alive at time `1`, when it
  dies, and dead at `3/2`; it bears no child, and `N_{3/2} = 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace DomainsTest.Biology.PopulationGenetics.SplittingTree

open Domains.Biology.PopulationGenetics.SplittingTree

example (PV : Measure ℝ≥0∞) [IsProbabilityMeasure PV] {b ν : ℝ} (hb : 0 < b) (hν : 0 < ν) :
    IsProbabilityMeasure (measure PV hb hν) := inferInstance

/-! ### The Yule tree: a scale function exists -/

/-- The Laplace exponent of `Λ = b δ_∞` (infinite lifetimes, birth rate `b ≥ 0`) is
`ψ(x) = x - b`. -/
theorem laplaceExponent_dirac_top {b : ℝ} (hb : 0 ≤ b) (x : ℝ) :
    laplaceExponent (ENNReal.ofReal b • Measure.dirac ∞) x = x - b := by
  rw [laplaceExponent, integral_smul_measure, integral_dirac]
  simp [ENNReal.toReal_ofReal hb]

/-- **Non-vacuity of `IsScaleFunction`**: `W(t) = e^{b t}` is the scale function of the Yule tree,
`Λ = b δ_∞`: for `x > b`, `∫_0^∞ e^{-x r} e^{b r} dr = 1 / (x - b)`. -/
theorem isScaleFunction_dirac_top {b : ℝ} (hb : 0 ≤ b) :
    IsScaleFunction (ENNReal.ofReal b • Measure.dirac ∞) fun t => Real.exp (b * t) := by
  refine ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn,
    fun x _ hψ => ?_⟩
  have hxb : b < x := by
    have := hψ x le_rfl
    rw [laplaceExponent_dirac_top hb] at this
    linarith
  have hfun : (fun r : ℝ => ((Real.exp (b * r) : ℝ) : ℂ)) =
      fun r : ℝ => Complex.exp ((b : ℂ) * (r : ℂ)) • (fun _ : ℝ => (1 : ℂ)) r := by
    funext r
    simp [Complex.ofReal_exp]
  rw [hfun, hasLaplace_exp_smul_iff, laplaceExponent_dirac_top hb]
  have hre : 0 < ((x : ℂ) - (b : ℂ)).re := by simp; linarith
  convert hasLaplace_one hre using 1
  push_cast
  ring

/-! ### The clonal scale function -/

example (W : ℝ → ℝ) (ν : ℝ) : clonalScale W ν 0 = W 0 := clonalScale_zero W ν

/-- For the Yule tree, `W(x) = e^{b x}`, the clonal scale function is
`W_ν(x) = (b e^{(b - ν) x} - ν) / (b - ν)` (`b ≠ ν`), the scale function of the linear
birth–death process with birth rate `b` and death rate `ν`. -/
theorem clonalScale_exp {b ν : ℝ} (hbν : b ≠ ν) (x : ℝ) :
    clonalScale (fun t => Real.exp (b * t)) ν x =
      (b * Real.exp ((b - ν) * x) - ν) / (b - ν) := by
  have hc : b - ν ≠ 0 := sub_ne_zero.mpr hbν
  have hint : ∫ y in (0 : ℝ)..x, Real.exp (b * y) * Real.exp (-(ν * y)) =
      (Real.exp ((b - ν) * x) - 1) / (b - ν) := by
    have : (fun y : ℝ => Real.exp (b * y) * Real.exp (-(ν * y))) =
        fun y => Real.exp ((b - ν) * y) := by
      funext y
      rw [← Real.exp_add]
      ring_nf
    rw [this, intervalIntegral.integral_comp_mul_left (fun y => Real.exp y) hc, integral_exp,
      mul_zero, Real.exp_zero, smul_eq_mul]
    field_simp
  rw [clonalScale, hint]
  have he : Real.exp (-(ν * x)) * Real.exp (b * x) = Real.exp ((b - ν) * x) := by
    rw [← Real.exp_add]
    ring_nf
  rw [he]
  field_simp
  ring

/-! ### A sample path -/

/-- A sample in which every individual lives forever, has its births at ages `2, 3, 4, …` (unit
interarrival times after a first one of `2`), and its mutations at ages `1, 2, 3, …`. -/
noncomputable def sample : Sample := fun _ => (∞, fun i => if i = 0 then 2 else 1, fun _ => 1)

lemma birthAge_sample (u : List ℕ) (j : ℕ) : birthAge sample u j = j + 2 := by
  induction j with
  | zero => simp [birthAge, PoissonProcess.arrivalTime, sample]
  | succ j ih =>
    simp only [birthAge, PoissonProcess.arrivalTime] at ih ⊢
    rw [Finset.sum_range_succ, ih]
    simp [sample]
    ring

lemma mutCount_sample_zero (u : List ℕ) : mutCount sample u 0 = 0 := by
  have : {n : ℕ | PoissonProcess.arrivalTime (fun i ω => (ω u).2.2 i) (n + 1) sample ≤
      (0 : ℝ).toNNReal} = ∅ := by
    ext n
    simp only [Set.mem_empty_iff_false, iff_false]
    intro h
    change PoissonProcess.arrivalTime _ (n + 1) sample ≤ (((0 : ℝ).toNNReal : ℝ≥0) : ℝ) at h
    have h' : PoissonProcess.arrivalTime (fun i ω => (ω u).2.2 i) (n + 1) sample = n + 1 := by
      simp [PoissonProcess.arrivalTime, sample]
    rw [h', Real.toNNReal_zero, NNReal.coe_zero] at h
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  rw [mutCount, PoissonProcess.count, this, Set.ncard_empty]

lemma birthTime_sample_nonneg (u : List ℕ) : 0 ≤ birthTime sample u := by
  induction u with
  | nil => simp [birthTime]
  | cons i v ih =>
    simp only [birthTime, birthAge_sample]
    have := Nat.cast_nonneg (α := ℝ) i
    linarith

/-- At time `0` only the ancestor is alive. -/
theorem isAlive_sample_zero (u : List ℕ) : IsAlive sample 0 u ↔ u = [] := by
  constructor
  · intro h
    rcases u with _ | ⟨j, u⟩
    · rfl
    · exfalso
      have hσ := birthTime_sample_nonneg u
      have h2 := h.2.1
      simp only [birthTime, birthAge_sample] at h2
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
  · rintro rfl
    exact ⟨trivial, by simp [birthTime], by simp [life, sample]⟩

theorem popSize_sample_zero : popSize sample 0 = 1 := by
  have : {u | IsAlive sample 0 u} = {[]} := by
    ext u
    exact isAlive_sample_zero u
  rw [popSize, this, Set.ncard_singleton]

lemma carriedAllele_sample_zero : carriedAllele sample 0 [] = none := by
  simp [carriedAllele, allele, birthTime, mutCount_sample_zero]

theorem ancestralCount_sample_zero : ancestralCount sample 0 = 1 := by
  have : {u | IsAlive sample 0 u ∧ carriedAllele sample 0 u = none} = {[]} := by
    ext u
    change IsAlive sample 0 u ∧ carriedAllele sample 0 u = none ↔ u = []
    rw [isAlive_sample_zero]
    constructor
    · exact fun h => h.1
    · rintro rfl
      exact ⟨rfl, carriedAllele_sample_zero⟩
  rw [ancestralCount, this, Set.ncard_singleton]

theorem derivedAlleleCount_sample_zero (k : ℕ) (hk : 1 ≤ k) :
    derivedAlleleCount sample 0 k = 0 := by
  have hc : ∀ x, carrierCount sample 0 x = 0 := by
    intro x
    have : {u | IsAlive sample 0 u ∧ carriedAllele sample 0 u = some x} = ∅ := by
      ext u
      change IsAlive sample 0 u ∧ carriedAllele sample 0 u = some x ↔ False
      rw [isAlive_sample_zero]
      constructor
      · rintro ⟨rfl, h⟩
        rw [carriedAllele_sample_zero] at h
        cases h
      · exact False.elim
    rw [carrierCount, this, Set.ncard_empty]
  have : {x | carrierCount sample 0 x = k} = ∅ := by
    ext x
    change carrierCount sample 0 x = k ↔ False
    rw [hc]
    exact ⟨fun h => by omega, False.elim⟩
  rw [derivedAlleleCount, this, Set.ncard_empty]

/-- At age `2` the ancestor has had two mutations, at ages `1` and `2`, and carries the allele
created by the second. -/
theorem carriedAllele_sample_two : carriedAllele sample 2 [] = some ([], 1) := by
  have : mutCount sample [] 2 = 2 := by
    rw [mutCount, PoissonProcess.count]
    have h : ((2 : ℝ).toNNReal : ℝ) = 2 := Real.coe_toNNReal _ (by norm_num)
    have hs : {n : ℕ | PoissonProcess.arrivalTime (fun i ω => (ω []).2.2 i) (n + 1) sample ≤
        (2 : ℝ).toNNReal} = {0, 1} := by
      ext n
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      change PoissonProcess.arrivalTime _ (n + 1) sample ≤ ((2 : ℝ).toNNReal : ℝ) ↔ _
      rw [h]
      simp only [PoissonProcess.arrivalTime, sample, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one]
      constructor
      · intro hn
        have : (n : ℝ) ≤ 1 := by push_cast at hn; linarith
        have : n ≤ 1 := by exact_mod_cast this
        omega
      · rintro (rfl | rfl) <;> norm_num
    rw [hs]
    simp
  simp [carriedAllele, allele, birthTime, this]

/-! ### A birth, inheritance and positive counts -/

/-- A sample in which every individual lives forever, bears children at ages `5/2, 7/2, …` and
mutates at ages `1, 2, 3, …`. -/
noncomputable def sample2 : Sample := fun _ => (∞, fun i => if i = 0 then 5 / 2 else 1, fun _ => 1)

/-- With unit mutation interarrival times, the number of mutations up to age `a ∈ [m, m + 1)`
is `m`. -/
lemma mutCount_of_unit (ω : Sample) (u : List ℕ) (h : ∀ i, (ω u).2.2 i = 1) (m : ℕ) {a : ℝ}
    (h1 : (m : ℝ) ≤ a) (h2 : a < m + 1) : mutCount ω u a = m := by
  have ha : 0 ≤ a := le_trans (Nat.cast_nonneg m) h1
  have hs : {n : ℕ | PoissonProcess.arrivalTime (fun i ω => (ω u).2.2 i) (n + 1) ω ≤
      a.toNNReal} = ↑(Finset.range m) := by
    ext n
    simp only [Finset.coe_range, Set.mem_Iio]
    change PoissonProcess.arrivalTime _ (n + 1) ω ≤ ((a.toNNReal : NNReal) : ℝ) ↔ n < m
    rw [Real.coe_toNNReal _ ha]
    simp only [PoissonProcess.arrivalTime, h, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
    push_cast
    constructor
    · intro hn
      have : (n : ℝ) < m := by linarith
      exact_mod_cast this
    · intro hn
      have : (n : ℝ) + 1 ≤ m := by exact_mod_cast hn
      linarith
  rw [mutCount, PoissonProcess.count, hs, Set.ncard_coe_finset, Finset.card_range]

lemma birthAge_sample2 (u : List ℕ) (j : ℕ) : birthAge sample2 u j = j + 5 / 2 := by
  induction j with
  | zero => simp [birthAge, PoissonProcess.arrivalTime, sample2]
  | succ j ih =>
    simp only [birthAge, PoissonProcess.arrivalTime] at ih ⊢
    rw [Finset.sum_range_succ, ih]
    simp [sample2]
    ring

lemma birthTime_sample2_nonneg (u : List ℕ) : 0 ≤ birthTime sample2 u := by
  induction u with
  | nil => simp [birthTime]
  | cons i v ih =>
    simp only [birthTime, birthAge_sample2]
    have := Nat.cast_nonneg (α := ℝ) i
    linarith

lemma isBorn_sample2 (u : List ℕ) : IsBorn sample2 u := by
  induction u with
  | nil => trivial
  | cons j v ih => exact ⟨ih, by simp [life, sample2]⟩

/-- Before time `5/2 + 5/2 = 5` only the ancestor and the children born before `t` are alive:
for `t < 7/2`, the ancestor and its first child (born at `5/2`) if `5/2 ≤ t`. -/
lemma isAlive_sample2 {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 7 / 2) (u : List ℕ) :
    IsAlive sample2 t u ↔ u = [] ∨ (u = [0] ∧ 5 / 2 ≤ t) := by
  constructor
  · rintro ⟨-, hσ, -⟩
    rcases u with _ | ⟨j, v⟩
    · exact Or.inl rfl
    · right
      simp only [birthTime, birthAge_sample2] at hσ
      rcases v with _ | ⟨i, w⟩
      · simp only [birthTime] at hσ
        have hj : j = 0 := by
          by_contra hj
          have : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
          linarith
        subst hj
        exact ⟨rfl, by simpa using hσ⟩
      · exfalso
        simp only [birthTime, birthAge_sample2] at hσ
        have := birthTime_sample2_nonneg w
        have := Nat.cast_nonneg (α := ℝ) i
        have := Nat.cast_nonneg (α := ℝ) j
        linarith
  · rintro (rfl | ⟨rfl, h⟩)
    · exact ⟨trivial, by simpa [birthTime] using ht0, by simp [life, sample2]⟩
    · refine ⟨isBorn_sample2 _, ?_, by simp [life, sample2]⟩
      simp [birthTime, birthAge_sample2, h]

/-- The first child, born at `5/2`, is alive at time `3`. -/
theorem isAlive_sample2_three : IsAlive sample2 3 [0] :=
  (isAlive_sample2 (by norm_num) (by norm_num) [0]).2 (Or.inr ⟨rfl, by norm_num⟩)

lemma unit_sample2 (u : List ℕ) (i : ℕ) : (sample2 u).2.2 i = 1 := rfl

/-- At time `3` the ancestor, of age `3`, has had three mutations and carries the allele of the
third. -/
theorem carriedAllele_sample2_three_root : carriedAllele sample2 3 [] = some ([], 2) := by
  have : mutCount sample2 [] 3 = 3 := mutCount_of_unit _ _ (unit_sample2 []) 3 (by norm_num)
    (by norm_num)
  simp [carriedAllele, allele, birthTime, this]

/-- At time `3` the first child, born at `5/2` and of age `1/2`, has no mutation of its own and
carries its mother's allele at age `5/2`, that of her second mutation. -/
theorem carriedAllele_sample2_three_child : carriedAllele sample2 3 [0] = some ([], 1) := by
  have h0 : mutCount sample2 [0] (3 - 5 / 2) = 0 :=
    mutCount_of_unit _ _ (unit_sample2 [0]) 0 (by norm_num) (by norm_num)
  have h1 : mutCount sample2 [] (5 / 2) = 2 :=
    mutCount_of_unit _ _ (unit_sample2 []) 2 (by norm_num) (by norm_num)
  have hb : birthAge sample2 [] 0 = 5 / 2 := by simp [birthAge_sample2]
  simp only [carriedAllele, allele, birthTime, hb, zero_add]
  simp only [h0, h1, ↓reduceIte]
  rfl

theorem popSize_sample2_three : popSize sample2 3 = 2 := by
  have : {u | IsAlive sample2 3 u} = {[], [0]} := by
    ext u
    change IsAlive sample2 3 u ↔ u = [] ∨ u = [0]
    rw [isAlive_sample2 (by norm_num) (by norm_num)]
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨h, by norm_num⟩
  rw [popSize, this, Set.ncard_pair (by simp)]

lemma alive_sample2_three (u : List ℕ) : IsAlive sample2 3 u ↔ u = [] ∨ u = [0] := by
  rw [isAlive_sample2 (by norm_num) (by norm_num)]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨h, by norm_num⟩

/-- At time `3` both individuals alive carry derived alleles. -/
theorem ancestralCount_sample2_three : ancestralCount sample2 3 = 0 := by
  have : {u | IsAlive sample2 3 u ∧ carriedAllele sample2 3 u = none} = ∅ := by
    ext u
    change IsAlive sample2 3 u ∧ carriedAllele sample2 3 u = none ↔ False
    rw [alive_sample2_three]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · rw [carriedAllele_sample2_three_root] at h
        cases h
      · rw [carriedAllele_sample2_three_child] at h
        cases h
    · exact False.elim
  rw [ancestralCount, this, Set.ncard_empty]

lemma carrierCount_sample2_three (x : List ℕ × ℕ) :
    carrierCount sample2 3 x = if x = ([], 2) ∨ x = ([], 1) then 1 else 0 := by
  by_cases h2 : x = ([], 2)
  · subst h2
    have : {u | IsAlive sample2 3 u ∧ carriedAllele sample2 3 u = some ([], 2)} = {[]} := by
      ext u
      change IsAlive sample2 3 u ∧ carriedAllele sample2 3 u = some ([], 2) ↔ u = []
      rw [alive_sample2_three]
      constructor
      · rintro ⟨rfl | rfl, h⟩
        · rfl
        · rw [carriedAllele_sample2_three_child] at h
          simp at h
      · rintro rfl
        exact ⟨Or.inl rfl, carriedAllele_sample2_three_root⟩
    rw [carrierCount, this, Set.ncard_singleton]
    simp
  by_cases h1 : x = ([], 1)
  · subst h1
    have : {u | IsAlive sample2 3 u ∧ carriedAllele sample2 3 u = some ([], 1)} = {[0]} := by
      ext u
      change IsAlive sample2 3 u ∧ carriedAllele sample2 3 u = some ([], 1) ↔ u = [0]
      rw [alive_sample2_three]
      constructor
      · rintro ⟨rfl | rfl, h⟩
        · rw [carriedAllele_sample2_three_root] at h
          simp at h
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, carriedAllele_sample2_three_child⟩
    rw [carrierCount, this, Set.ncard_singleton]
    simp
  have : {u | IsAlive sample2 3 u ∧ carriedAllele sample2 3 u = some x} = ∅ := by
    ext u
    change IsAlive sample2 3 u ∧ carriedAllele sample2 3 u = some x ↔ False
    rw [alive_sample2_three]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · rw [carriedAllele_sample2_three_root] at h
        exact h2 (Option.some_injective _ h).symm
      · rw [carriedAllele_sample2_three_child] at h
        exact h1 (Option.some_injective _ h).symm
    · exact False.elim
  rw [carrierCount, this, Set.ncard_empty]
  simp only [h2, h1, or_self, ↓reduceIte]

/-- At time `3` two derived alleles are carried by exactly one individual each:
`A_θ(1, 3) = 2`. -/
theorem derivedAlleleCount_sample2_three : derivedAlleleCount sample2 3 1 = 2 := by
  have : {x | carrierCount sample2 3 x = 1} = {([], 2), ([], 1)} := by
    ext x
    change carrierCount sample2 3 x = 1 ↔ x = ([], 2) ∨ x = ([], 1)
    rw [carrierCount_sample2_three]
    split_ifs with h <;> simp [h]
  rw [derivedAlleleCount, this, Set.ncard_pair (by simp)]

/-- At time `11/4` the ancestor (two mutations) and its child (none of its own, born at `5/2`)
both carry the allele of the ancestor's second mutation: `A_θ(2, 11/4) = 1`. -/
theorem derivedAlleleCount_sample2_eleven_quarters :
    derivedAlleleCount sample2 (11 / 4) 2 = 1 := by
  have hroot : carriedAllele sample2 (11 / 4) [] = some ([], 1) := by
    have : mutCount sample2 [] (11 / 4) = 2 :=
      mutCount_of_unit _ _ (unit_sample2 []) 2 (by norm_num) (by norm_num)
    simp [carriedAllele, allele, birthTime, this]
  have hchild : carriedAllele sample2 (11 / 4) [0] = some ([], 1) := by
    have h0 : mutCount sample2 [0] (11 / 4 - 5 / 2) = 0 :=
      mutCount_of_unit _ _ (unit_sample2 [0]) 0 (by norm_num) (by norm_num)
    have h1 : mutCount sample2 [] (5 / 2) = 2 :=
      mutCount_of_unit _ _ (unit_sample2 []) 2 (by norm_num) (by norm_num)
    have hb : birthAge sample2 [] 0 = 5 / 2 := by simp [birthAge_sample2]
    simp only [carriedAllele, allele, birthTime, hb, zero_add]
    simp only [h0, h1, ↓reduceIte]
    rfl
  have halive (u : List ℕ) : IsAlive sample2 (11 / 4) u ↔ u = [] ∨ u = [0] := by
    rw [isAlive_sample2 (by norm_num) (by norm_num)]
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨h, by norm_num⟩
  have hc (x : List ℕ × ℕ) : carrierCount sample2 (11 / 4) x = if x = ([], 1) then 2 else 0 := by
    by_cases hx : x = ([], 1)
    · subst hx
      have : {u | IsAlive sample2 (11 / 4) u ∧ carriedAllele sample2 (11 / 4) u = some ([], 1)} =
          {[], [0]} := by
        ext u
        change IsAlive sample2 (11 / 4) u ∧ carriedAllele sample2 (11 / 4) u = some ([], 1) ↔
          u = [] ∨ u = [0]
        rw [halive]
        constructor
        · exact fun h => h.1
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hroot⟩
          · exact ⟨Or.inr rfl, hchild⟩
      rw [carrierCount, this, Set.ncard_pair (by simp)]
      simp
    · have : {u | IsAlive sample2 (11 / 4) u ∧ carriedAllele sample2 (11 / 4) u = some x} = ∅ := by
        ext u
        change IsAlive sample2 (11 / 4) u ∧ carriedAllele sample2 (11 / 4) u = some x ↔ False
        rw [halive]
        constructor
        · rintro ⟨rfl | rfl, h⟩
          · rw [hroot] at h
            exact hx (Option.some_injective _ h).symm
          · rw [hchild] at h
            exact hx (Option.some_injective _ h).symm
        · exact False.elim
      rw [carrierCount, this, Set.ncard_empty]
      simp only [hx, ↓reduceIte]
  have : {x | carrierCount sample2 (11 / 4) x = 2} = {([], 1)} := by
    ext x
    change carrierCount sample2 (11 / 4) x = 2 ↔ x = ([], 1)
    rw [hc]
    split_ifs with h <;> simp [h]
  rw [derivedAlleleCount, this, Set.ncard_singleton]

/-! ### A death -/

/-- A sample in which every individual lives for one unit of time and bears its children at
ages `2, 4, …`, after its death, and so bears none. -/
noncomputable def sample3 : Sample := fun _ => (1, fun _ => 2, fun _ => 1)

/-- The ancestor is alive at time `1`, when it dies (the closed convention of `IsAlive`). -/
theorem isAlive_sample3_one : IsAlive sample3 1 [] :=
  ⟨trivial, by simp [birthTime], by simp [birthTime, life, sample3]⟩

/-- The ancestor is dead at time `3/2`. -/
theorem not_isAlive_sample3 : ¬ IsAlive sample3 (3 / 2) [] := by
  rintro ⟨-, -, h⟩
  simp only [birthTime, sub_zero, life, sample3] at h
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at h
  norm_num at h

/-- Its first child is never born: it would be born at age `2`, after the ancestor's death. -/
theorem not_isBorn_sample3 : ¬ IsBorn sample3 [0] := by
  rintro ⟨-, h⟩
  simp only [birthAge, PoissonProcess.arrivalTime, life, sample3, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at h
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at h
  norm_num at h

theorem popSize_sample3 : popSize sample3 (3 / 2) = 0 := by
  have : {u | IsAlive sample3 (3 / 2) u} = ∅ := by
    ext u
    change IsAlive sample3 (3 / 2) u ↔ False
    refine ⟨fun h => ?_, False.elim⟩
    rcases u with _ | ⟨j, v⟩
    · exact not_isAlive_sample3 h
    · have hb : IsBorn sample3 (j :: v) := h.1
      have hroot : ∀ w : List ℕ, ∀ i, ¬ IsBorn sample3 (i :: w) := by
        intro w
        induction w with
        | nil =>
          rintro i ⟨-, h⟩
          simp only [birthAge, PoissonProcess.arrivalTime, life, sample3, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul] at h
          rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at h
          push_cast at h
          have := Nat.cast_nonneg (α := ℝ) i
          linarith
        | cons k w ih => exact fun i h => ih k h.1
      exact hroot v j hb
  rw [popSize, this, Set.ncard_empty]

end DomainsTest.Biology.PopulationGenetics.SplittingTree
