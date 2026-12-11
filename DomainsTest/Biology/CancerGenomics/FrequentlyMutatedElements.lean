/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.FrequentlyMutatedElements
public import MathlibExt.Probability.Combinatorics.RandomSubset
public import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the Poisson-binomial test for frequently mutated regulatory elements

For every cohort, `elementPValue` is `1` at zero mutated samples, and `0` at any positive count
for an element of length zero. For two samples with `1` and `2` variants over `10` covered base
pairs and an element of one base pair, the success probabilities are `1/10` and `1/5`, so the
p-values of one and of two mutated samples are `1 - (9/10) (4/5) = 7/25` and
`(1/10) (1/5) = 1/50`; the p-value of two mutated samples grows to `(19/100) (9/25) = 171/2500`
for an element of two base pairs, as `elementPValue_mono_length` says it must. Without its
hypothesis `n_k ≤ n_cov`, under which `elementPValue` is a probability, the formula can decrease
with the length.

Benjamini–Hochberg can call fewer elements than the uncorrected p-values: at level `0.03` an
element with p-value `1/50` tested alone is called frequently mutated, but tested together with
an element of p-value `171/2500` neither is, as the thresholds are `0.015` and `0.03`; at level
`0.05` the first is called and the second is not. Without valid rates the score `elementPValue`
need not be a probability, and the calling rule still applies to it: a score `-3` is called at
level `1/4`.

The hypotheses of the null model are satisfiable for every cohort and element length whenever
`n_k ≤ n_cov`: the coordinate events of the finite product of Bernoulli measures
`randomSubsetLaw` on `Fin S × Fin n → Bool` are mutually independent with the prescribed
probabilities. On that model the two-sample cohort above has two mutated samples with probability
`1/50`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathlibExt.Probability.Statistics.MultipleTesting
open MathlibExt.Probability.Combinatorics.RandomSubset
open Domains.Biology.CancerGenomics.FrequentlyMutatedElements

namespace DomainsTest.Biology.CancerGenomics.FrequentlyMutatedElements

/-- For every cohort, `elementPValue` is `1` at zero mutated samples: the masses sum to one. -/
example {S : ℕ} (nSNV : Fin S → ℕ) (nCov n : ℕ) : elementPValue nSNV nCov n 0 = 1 := by
  rw [elementPValue, poissonBinomialTail, ← Nat.range_succ_eq_Icc_zero, sum_poissonBinomialPMF]

/-- For an element of length zero, `elementPValue` is `0` at every positive number of mutated
samples. -/
example {S : ℕ} (nSNV : Fin S → ℕ) (nCov s : ℕ) : elementPValue nSNV nCov 0 (s + 1) = 0 := by
  simp only [elementPValue, pow_zero, sub_self, poissonBinomialTail, poissonBinomialPMF_const]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [zero_pow (by have := (Finset.mem_Icc.mp hj).1; omega)]
  ring

/-- The success probabilities of two samples with `1` and `2` variants over `10` covered base
pairs, for an element of `n` base pairs: `1 - (9/10) ^ n` and `1 - (4/5) ^ n`. -/
lemma hitProbabilities (n : ℕ) :
    (fun k : Fin 2 => 1 - (1 - (((![1, 2] : Fin 2 → ℕ) k : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) ^ n) =
      (Fin.cons (1 - (9 / 10) ^ n) (Fin.cons (1 - (4 / 5) ^ n) Fin.elim0) : Fin 2 → ℝ) := by
  funext k
  fin_cases k <;> norm_num

/-- For the two-sample cohort, the p-value of one mutated sample in an element of `n` base pairs
is `1 - (9/10) ^ n (4/5) ^ n`. -/
lemma elementPValue_one (n : ℕ) :
    elementPValue ![1, 2] 10 n 1 = 1 - (9 / 10) ^ n * (4 / 5) ^ n := by
  rw [elementPValue, hitProbabilities]
  refine (poissonBinomialTail_cons_succ _ _ 0).trans ?_
  rw [poissonBinomialTail_cons_succ, poissonBinomialPMF_cons_zero]
  simp [poissonBinomialTail, poissonBinomialPMF]
  ring

/-- For the two-sample cohort, the p-value of two mutated samples in an element of `n` base
pairs is `(1 - (9/10) ^ n) (1 - (4/5) ^ n)`. -/
lemma elementPValue_two (n : ℕ) :
    elementPValue ![1, 2] 10 n 2 = (1 - (9 / 10) ^ n) * (1 - (4 / 5) ^ n) := by
  rw [elementPValue, hitProbabilities]
  refine (poissonBinomialTail_cons_succ _ _ 1).trans ?_
  rw [poissonBinomialTail_cons_succ, poissonBinomialPMF_cons_succ,
    poissonBinomialPMF_eq_zero_of_lt _ (by norm_num : 0 < 0 + 1)]
  simp [poissonBinomialTail, poissonBinomialPMF]

/-- An element of one base pair: the p-value of one mutated sample is
`1 - (9/10) (4/5) = 7/25`. -/
example : elementPValue ![1, 2] 10 1 1 = 7 / 25 := by
  rw [elementPValue_one]
  norm_num

/-- An element of one base pair: the p-value of two mutated samples is `(1/10) (1/5) = 1/50`. -/
example : elementPValue ![1, 2] 10 1 2 = 1 / 50 := by
  rw [elementPValue_two]
  norm_num

/-- An element of two base pairs: the p-value of two mutated samples is
`(19/100) (9/25) = 171/2500`. -/
example : elementPValue ![1, 2] 10 2 2 = 171 / 2500 := by
  rw [elementPValue_two]
  norm_num

/-- A longer element has a p-value at least as large (here `1/50 ≤ 171/2500`). -/
example : elementPValue ![1, 2] 10 1 2 ≤ elementPValue ![1, 2] 10 2 2 :=
  elementPValue_mono_length (fun k => by fin_cases k <;> decide) (by norm_num) 2

/-- The hypothesis `n_k ≤ n_cov` of `elementPValue_mono_length` is needed: with `3` variants
over one covered base pair the ratio `n_k / n_cov` is `3`, the entries `1 - (1 - 3) ^ n` of the
vector in `elementPValue` are `3` and `-3` for `n = 1, 2`, and `elementPValue` at one mutated
sample decreases from `3` to `-3` as the length grows. -/
example : elementPValue ![3] 1 2 1 < elementPValue ![3] 1 1 1 := by
  have h (n : ℕ) : elementPValue ![3] 1 n 1 = 1 - (-2) ^ n := by
    have hv : (fun k : Fin 1 => 1 - (1 - (((![3] : Fin 1 → ℕ) k : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ n) =
        (Fin.cons (1 - (-2) ^ n) Fin.elim0 : Fin 1 → ℝ) := by
      funext k
      fin_cases k
      norm_num
    rw [elementPValue, hv]
    refine (poissonBinomialTail_cons_succ _ _ 0).trans ?_
    simp [poissonBinomialTail, poissonBinomialPMF]
  rw [h, h]
  norm_num

/-- Two elements tested in the two-sample cohort, of one and two base pairs, each with two
mutated samples, have p-values `1/50` and `171/2500`. -/
lemma pValues_two_elements :
    (fun i : Fin 2 =>
      elementPValue ![1, 2] 10 ((![1, 2] : Fin 2 → ℕ) i) ((![2, 2] : Fin 2 → ℕ) i)) =
      ![1 / 50, 171 / 2500] := by
  funext i
  fin_cases i <;> norm_num [elementPValue_two]

/-- At level `0.03` the Benjamini–Hochberg thresholds for two p-values are `0.015` and `0.03`:
none of `1/50` and `171/2500` is below the first, and only one is below the second, so the
step-up index is `0`. -/
lemma bhIndex_two_elements : bhIndex (3 / 100) (![1 / 50, 171 / 2500] : Fin 2 → ℝ) = 0 := by
  have h1 : numBelow (![1 / 50, 171 / 2500] : Fin 2 → ℝ)
      (3 / 100 * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = 0 := by
    rw [numBelow, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    fin_cases i <;> norm_num
  have h2 : numBelow (![1 / 50, 171 / 2500] : Fin 2 → ℝ)
      (3 / 100 * ((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = 1 := by
    rw [numBelow, show (Finset.univ.filter fun i => (![1 / 50, 171 / 2500] : Fin 2 → ℝ) i ≤
      3 / 100 * ((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = {0} by ext i; fin_cases i <;> norm_num]
    rfl
  have hne1 : bhIndex (3 / 100) (![1 / 50, 171 / 2500] : Fin 2 → ℝ) ≠ 1 := by
    intro h
    have := bhIndex_le_numBelow (3 / 100) (![1 / 50, 171 / 2500] : Fin 2 → ℝ)
    rw [h, h1] at this
    omega
  have hne2 : bhIndex (3 / 100) (![1 / 50, 171 / 2500] : Fin 2 → ℝ) ≠ 2 := by
    intro h
    have := bhIndex_le_numBelow (3 / 100) (![1 / 50, 171 / 2500] : Fin 2 → ℝ)
    rw [h, h2] at this
    omega
  have hle := bhIndex_le (3 / 100) (![1 / 50, 171 / 2500] : Fin 2 → ℝ)
  omega

/-- Tested together, neither element is called frequently mutated at level `0.03`, although the
first has p-value `1/50 ≤ 0.03`. -/
example : frequentlyMutatedElements ![1, 2] 10 ![1, 2] ![2, 2] (3 / 100) = ∅ := by
  rw [frequentlyMutatedElements, pValues_two_elements, bhRejections, bhIndex_two_elements]
  ext i
  fin_cases i <;> norm_num

/-- Tested alone, the element of one base pair with p-value `1/50` is called frequently mutated
at level `0.03`. -/
example : frequentlyMutatedElements ![1, 2] 10 ![1] ![2] (3 / 100) = {0} := by
  have hp : (fun i : Fin 1 => elementPValue ![1, 2] 10 ((![1] : Fin 1 → ℕ) i)
      ((![2] : Fin 1 → ℕ) i)) = ![1 / 50] := by
    funext i
    fin_cases i
    norm_num [elementPValue_two]
  have hidx : bhIndex (3 / 100) (![1 / 50] : Fin 1 → ℝ) = 1 := by
    have h1 : numBelow (![1 / 50] : Fin 1 → ℝ) (3 / 100 * ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) = 1 := by
      rw [numBelow, show (Finset.univ.filter fun i => (![1 / 50] : Fin 1 → ℝ) i ≤
        3 / 100 * ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) = {0} by ext i; fin_cases i; norm_num]
      rfl
    exact le_antisymm (bhIndex_le _ _) (le_bhIndex le_rfl (by rw [h1]))
  rw [frequentlyMutatedElements, hp, bhRejections, hidx]
  ext i
  fin_cases i
  norm_num

/-- At level `0.05` the thresholds are `0.025` and `0.05`: the element with p-value `1/50` is
called frequently mutated, and the one with p-value `171/2500` is not. -/
example : frequentlyMutatedElements ![1, 2] 10 ![1, 2] ![2, 2] (1 / 20) = {0} := by
  have h1 : numBelow (![1 / 50, 171 / 2500] : Fin 2 → ℝ)
      (1 / 20 * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = 1 := by
    rw [numBelow, show (Finset.univ.filter fun i => (![1 / 50, 171 / 2500] : Fin 2 → ℝ) i ≤
      1 / 20 * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = {0} by ext i; fin_cases i <;> norm_num]
    rfl
  have h2 : numBelow (![1 / 50, 171 / 2500] : Fin 2 → ℝ)
      (1 / 20 * ((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = 1 := by
    rw [numBelow, show (Finset.univ.filter fun i => (![1 / 50, 171 / 2500] : Fin 2 → ℝ) i ≤
      1 / 20 * ((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = {0} by ext i; fin_cases i <;> norm_num]
    rfl
  have hidx : bhIndex (1 / 20) (![1 / 50, 171 / 2500] : Fin 2 → ℝ) = 1 := by
    have hge : 1 ≤ bhIndex (1 / 20) (![1 / 50, 171 / 2500] : Fin 2 → ℝ) :=
      le_bhIndex (by norm_num) (by rw [h1])
    have hne2 : bhIndex (1 / 20) (![1 / 50, 171 / 2500] : Fin 2 → ℝ) ≠ 2 := by
      intro h
      have := bhIndex_le_numBelow (1 / 20) (![1 / 50, 171 / 2500] : Fin 2 → ℝ)
      rw [h, h2] at this
      omega
    have hle := bhIndex_le (1 / 20) (![1 / 50, 171 / 2500] : Fin 2 → ℝ)
    omega
  rw [frequentlyMutatedElements, pValues_two_elements, bhRejections, hidx]
  ext i
  fin_cases i <;> norm_num

/-- Without valid rates the score is no p-value, yet the calling rule still applies to it: one
sample with `6` variants over `2` covered base pairs has "rate" `3`, so an element of two base
pairs mutated in that sample has score `1 - (1 - 3) ^ 2 = -3`, and Benjamini–Hochberg at level
`1/4` calls it. -/
example :
    elementPValue ![6] 2 2 1 = -3 ∧ frequentlyMutatedElements ![6] 2 ![2] ![1] (1 / 4) = {0} := by
  have hv : (fun k : Fin 1 => 1 - (1 - (((![6] : Fin 1 → ℕ) k : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) ^ 2) =
      (Fin.cons (-3) Fin.elim0 : Fin 1 → ℝ) := by
    funext k
    fin_cases k
    norm_num
  have hs : elementPValue ![6] 2 2 1 = -3 := by
    rw [elementPValue, hv]
    refine (poissonBinomialTail_cons_succ _ _ 0).trans ?_
    simp [poissonBinomialTail, poissonBinomialPMF]
  have hp : (fun i : Fin 1 =>
      elementPValue ![6] 2 ((![2] : Fin 1 → ℕ) i) ((![1] : Fin 1 → ℕ) i)) = ![-3] := by
    funext i
    fin_cases i
    exact hs
  have h1 : numBelow (![-3] : Fin 1 → ℝ) (1 / 4 * ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) = 1 := by
    rw [numBelow, show (Finset.univ.filter fun i => (![-3] : Fin 1 → ℝ) i ≤
      1 / 4 * ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) = {0} by ext i; fin_cases i; norm_num]
    rfl
  have hidx : bhIndex (1 / 4) (![-3] : Fin 1 → ℝ) = 1 :=
    le_antisymm (bhIndex_le _ _) (le_bhIndex le_rfl (by rw [h1]))
  refine ⟨hs, ?_⟩
  rw [frequentlyMutatedElements, hp, bhRejections, hidx]
  ext i
  fin_cases i
  norm_num

/-- For any cohort, a frequently mutated element has score `elementPValue` at most the level. -/
example {S E : ℕ} (nSNV : Fin S → ℕ) (nCov : ℕ) (len obs : Fin E → ℕ) (i : Fin E)
    (hi : i ∈ frequentlyMutatedElements nSNV nCov len obs (1 / 4)) :
    elementPValue nSNV nCov (len i) (obs i) ≤ 1 / 4 :=
  elementPValue_le_of_mem_frequentlyMutatedElements (by norm_num) hi

/-- For a finite index type `J`, the coordinate events of the finite product of Bernoulli
measures `randomSubsetLaw p` on `J → Bool` are mutually independent under it. -/
lemma iIndepSet_coord {J : Type*} [Fintype J] (p : J → unitInterval) :
    iIndepSet (fun x => {ω : J → Bool | ω x = true}) (randomSubsetLaw p) := by
  rw [randomSubsetLaw]
  have hf := iIndepFun_pi (μ := fun x => bernoulliMeasure true false (p x))
    (X := fun _ => (id : Bool → Bool)) fun _ => aemeasurable_id
  rw [iIndepSet_iff_meas_biInter fun x => measurableSet_eq_fun (measurable_pi_apply x)
    measurable_const]
  intro S
  exact hf.meas_biInter fun x _ => ⟨{true}, measurableSet_singleton _, rfl⟩

/-- For a finite index type `J`, the coordinate event `{ω | ω x = true}` has probability `p x`
under the finite product of Bernoulli measures `randomSubsetLaw p`. -/
lemma measureReal_coord {J : Type*} [Fintype J] (p : J → unitInterval) (x : J) :
    (randomSubsetLaw p).real {ω | ω x = true} = p x := by
  rw [randomSubsetLaw]
  have h := (measurePreserving_eval (fun x => bernoulliMeasure true false (p x))
    x).measureReal_preimage (s := {true}) (measurableSet_singleton _).nullMeasurableSet
  rw [show {ω : J → Bool | ω x = true} = Function.eval x ⁻¹' ({true} : Set Bool) from rfl, h]
  simp

/-- The background rate `n_k / n_cov` as a point of the unit interval, when `n_k ≤ n_cov`. -/
noncomputable def rate {S : ℕ} (nSNV : Fin S → ℕ) (nCov : ℕ) (hle : ∀ k, nSNV k ≤ nCov)
    (k : Fin S) : unitInterval :=
  ⟨(nSNV k : ℝ) / nCov, by positivity,
    div_le_one_of_le₀ (by exact_mod_cast hle k) (Nat.cast_nonneg _)⟩

/-- **Non-vacuity of the null model.** For every cohort with `n_k ≤ n_cov` and every element
length `n`, the coordinate events of the finite product of Bernoulli measures `randomSubsetLaw`
with parameters `n_k / n_cov` satisfy the hypotheses of `measureReal_le_ncard_eq_elementPValue`,
which then gives the p-value as the probability of at least `s` mutated samples. -/
example {S : ℕ} (nSNV : Fin S → ℕ) (nCov n : ℕ) (hle : ∀ k, nSNV k ≤ nCov) (s : ℕ) :
    let μ := randomSubsetLaw fun x : Fin S × Fin n => rate nSNV nCov hle x.1
    let M : Fin S → Fin n → Set (Fin S × Fin n → Bool) := fun k b => {ω | ω (k, b) = true}
    (∀ k b, MeasurableSet (M k b)) ∧ iIndepSet (Function.uncurry M) μ ∧
      (∀ k b, μ.real (M k b) = (nSNV k : ℝ) / nCov) ∧
      μ.real {ω | s ≤ {k | ∃ b, ω ∈ M k b}.ncard} = elementPValue nSNV nCov n s := by
  intro μ M
  have hM : ∀ k b, MeasurableSet (M k b) := fun k b =>
    measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have hind : iIndepSet (Function.uncurry M) μ := by
    convert iIndepSet_coord (fun x : Fin S × Fin n => rate nSNV nCov hle x.1) using 1
    ext ⟨k, b⟩
    rfl
  have hp : ∀ k b, μ.real (M k b) = (nSNV k : ℝ) / nCov := fun k b =>
    measureReal_coord _ (k, b)
  exact ⟨hM, hind, hp, measureReal_le_ncard_eq_elementPValue hM hind hp s⟩

/-- On the product model, two samples with `1` and `2` variants over `10` base pairs and an
element of one base pair have two mutated samples with probability `1/50`. -/
example :
    let μ := randomSubsetLaw fun x : Fin 2 × Fin 1 =>
      rate ![1, 2] 10 (fun k => by fin_cases k <;> decide) x.1
    μ.real {ω | 2 ≤ {k : Fin 2 | ∃ b : Fin 1, ω (k, b) = true}.ncard} = 1 / 50 := by
  intro μ
  have hM : ∀ (k : Fin 2) (b : Fin 1), MeasurableSet {ω : Fin 2 × Fin 1 → Bool | ω (k, b) = true} :=
    fun k b => measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have hind : iIndepSet (Function.uncurry fun (k : Fin 2) (b : Fin 1) =>
      {ω : Fin 2 × Fin 1 → Bool | ω (k, b) = true}) μ := by
    convert iIndepSet_coord (fun x : Fin 2 × Fin 1 =>
      rate ![1, 2] 10 (fun k => by fin_cases k <;> decide) x.1) using 1
    ext ⟨k, b⟩
    rfl
  refine (measureReal_le_ncard_eq_elementPValue (nSNV := ![1, 2]) (nCov := 10) hM hind
    (fun k b => measureReal_coord _ (k, b)) 2).trans ?_
  rw [elementPValue_two]
  norm_num

end DomainsTest.Biology.CancerGenomics.FrequentlyMutatedElements
