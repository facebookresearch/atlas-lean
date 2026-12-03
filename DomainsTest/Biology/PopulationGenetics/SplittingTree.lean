/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.SplittingTree
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Tests for splitting trees with neutral Poissonian mutations

* The law of the tree is a probability measure, for every lifetime law and positive rates.
* Non-vacuity of `IsScaleFunction`: for the Yule tree (infinite lifetimes, `Λ = b δ_∞`), the
  Laplace exponent is `ψ(x) = x - b` and `W(t) = e^{b t}` is its scale function.
* The clonal scale function starts at `W 0`.
* On a sample where every individual lives forever, bears children at ages `2, 3, 4, …` and
  mutates at ages `1, 2, 3, …`: at time `0` the ancestor is the only individual alive, it carries
  the ancestral allele and there is no derived allele; at time `2` it carries the allele created
  by its second mutation.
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
  have hfun : (fun r => Real.exp (-(x * r)) * Real.exp (b * r)) =
      fun r => Real.exp ((b - x) * r) := by
    funext r
    rw [← Real.exp_add]
    ring_nf
  rw [hfun, laplaceExponent_dirac_top hb]
  refine ⟨integrableOn_exp_mul_Ioi (by linarith) 0, ?_⟩
  rw [integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero,
    div_eq_div_iff (by linarith) (by linarith)]
  ring

/-! ### The clonal scale function -/

example (W : ℝ → ℝ) (ν : ℝ) : clonalScale W ν 0 = W 0 := clonalScale_zero W ν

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

end DomainsTest.Biology.PopulationGenetics.SplittingTree
