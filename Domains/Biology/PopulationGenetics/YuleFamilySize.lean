/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.YuleImmigration
public import MathlibExt.Probability.BranchingProcess.LinearBirthDeath
import MathlibExt.Probability.Distributions.Hypoexponential
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.Order.Interval.Set.Nat

/-!
# The size of an immigrant family at a fixed age

The independent exponential holding times have successive rates `1, 2, …`. The chance of
occupying the state between the `l`-th and the next jump is the hypoexponential occupancy
probability. For these particular rates its partial fractions give the binomial expansion of
`exp (-s) * (1 - exp (-s)) ^ l`.
-/

open Finset MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Domains.Biology.PopulationGenetics.YuleImmigration

private lemma prod_fact (n : ℕ) : (∏ j ∈ range n, ((j : ℝ) + 1)) = n.factorial := by
  exact_mod_cast Finset.prod_range_add_one_eq_factorial n

private lemma prod_before (n : ℕ) :
    (∏ j ∈ range n, ((j : ℝ) - n)) = (-1 : ℝ) ^ n * n.factorial := by
  have hp : (∏ j ∈ range n, ((j : ℝ) - n)) =
      ∏ j ∈ range n, ((-1 : ℝ) * ((n - 1 - j : ℕ) + 1 : ℝ)) := by
    refine prod_congr rfl fun j hj ↦ ?_
    have hj' := mem_range.mp hj
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    ring
  rw [hp, prod_mul_distrib, prod_const, card_range,
    prod_range_reflect (fun j : ℕ ↦ (j : ℝ) + 1), prod_fact]

private lemma prod_differences (n i : ℕ) (hi : i ≤ n) :
    (∏ j ∈ (range (n + 1)).erase i, ((j : ℝ) - i)) =
      (-1 : ℝ) ^ i * i.factorial * (n - i).factorial := by
  induction n with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hi; simp
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le hi with h | rfl
    · have h' : i ≤ n := by omega
      rw [range_add_one, erase_insert_of_ne (by omega : n + 1 ≠ i), prod_insert (by simp), ih h',
        show n + 1 - i = (n - i) + 1 by omega, Nat.factorial_succ]
      push_cast [Nat.cast_sub h']
      ring
    · rw [range_add_one, erase_insert (by simp), prod_before]
      simp

private lemma yule_occupancy (n : ℕ) (s : ℝ) :
    hypoexpOccupancy (fun i : ℕ ↦ (i : ℝ) + 1) n s =
      Real.exp (-s) * (1 - Real.exp (-s)) ^ n := by
  let x := Real.exp (-s)
  have hx (i : ℕ) : Real.exp (-(((i : ℝ) + 1) * s)) = x * x ^ i := by
    rw [show -(((i : ℝ) + 1) * s) = -s + (i : ℝ) * (-s) by ring,
      Real.exp_add, Real.exp_nat_mul]
  have hb : (1 - x) ^ n = ∑ i ∈ range (n + 1), (-x) ^ i * n.choose i := by
    simpa [sub_eq_add_neg, add_comm] using add_pow (-x) 1 n
  change hypoexpOccupancy _ n s = x * (1 - x) ^ n
  rw [hypoexpOccupancy, prod_fact, hb, Finset.mul_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  simp only [add_sub_add_right_eq_sub, prod_differences n i hi', hx]
  have hc : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  rw [← hc, show -x = (-1 : ℝ) * x by ring, mul_pow]
  have hi2 : ((-1 : ℝ) ^ i) * (-1 : ℝ) ^ i = 1 := by rw [← mul_pow]; norm_num
  field_simp
  linear_combination -x ^ (i + 1) * (n.choose i : ℝ) * hi2

private lemma size_succ_iff_gap {Ω : Type*} (T : ℕ → Ω → ℝ) (E : ℕ → ℕ → Ω → ℝ)
    (k n : ℕ) (s : ℝ) (ω : Ω) (hω : ∀ i, 0 ≤ E k i ω) :
    familySize T E k (birthTime T E k 0 ω + s) ω = n + 1 ↔
      (∑ i ∈ range n, E k i ω) ≤ s ∧ s < ∑ i ∈ range (n + 1), E k i ω := by
  let A := {j : ℕ | (∑ i ∈ range j, E k i ω) ≤ s}
  have hm := PoissonProcess.arrivalTime_mono (E k) ω hω
  change Monotone (fun j : ℕ ↦ ∑ i ∈ range j, E k i ω) at hm
  have ha : familySize T E k (birthTime T E k 0 ω + s) ω = A.ncard := by
    simp [familySize, birthTime, A]
  rw [ha]
  constructor
  · intro h
    have hf := finite_of_ncard_pos (s := A) (by omega)
    constructor
    · by_contra! hn
      have hsub : A ⊆ Set.Iio n := fun j hj ↦ by
        change j < n
        by_contra! hnj
        exact hn.not_ge ((hm hnj).trans hj)
      have := ncard_le_ncard hsub
      rw [ncard_Iio_nat] at this
      omega
    · by_contra! hn
      have hsub : Set.Iio (n + 2) ⊆ A := fun j hj ↦ (hm (Nat.lt_succ_iff.mp hj)).trans hn
      have := ncard_le_ncard hsub hf
      rw [ncard_Iio_nat] at this
      omega
  · rintro ⟨hlo, hhi⟩
    have heq : A = Set.Iio (n + 1) := by
      ext j
      change (∑ i ∈ range j, E k i ω) ≤ s ↔ j < n + 1
      constructor
      · intro hj
        by_contra! hnj
        exact hhi.not_ge ((hm hnj).trans hj)
      · intro hj
        exact (hm (by omega : j ≤ n)).trans hlo
    rw [heq, ncard_Iio_nat]

private lemma ae_holding_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ : ℝ≥0} {T : ℕ → Ω → ℝ} {E : ℕ → ℕ → Ω → ℝ}
    (h : IsYuleImmigration θ T E P) (k : ℕ) : ∀ᵐ ω ∂P, ∀ i, 0 ≤ E k i ω := by
  rw [ae_all_iff]
  intro i
  have h' := PoissonProcess.ae_interarrival_pos (r := (i : ℝ≥0) + 1) (by positivity)
    (T := fun _ : ℕ ↦ E k i) (P := P) (fun _ ↦ by simpa using h.hasLaw_holding k i)
  filter_upwards [h'] with ω hω using (hω 0).le

/-- At age `s ≥ 0` in an immigration process of positive rate, the probability that family `k`
contains exactly `n + 1` members is `exp (-s) * (1 - exp (-s)) ^ n`.

Sources: da Silva, Jamshidpey and Tavaré, *Another view of sequential sampling in the birth
process with immigration*, arXiv:2210.07307v2, §2, equation (1). -/
public theorem IsYuleImmigration.prob_familySize_succ {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {θ : ℝ≥0} {T : ℕ → Ω → ℝ} {E : ℕ → ℕ → Ω → ℝ}
    (h : IsYuleImmigration θ T E P) (hθ : 0 < θ) (k n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    P.real {ω | familySize T E k (birthTime T E k 0 ω + s) ω = n + 1} =
      Real.exp (-s) * (1 - Real.exp (-s)) ^ n := by
  have := h.isProbabilityMeasure hθ
  let u := fun i : ℕ ↦ (i : ℝ) + 1
  have hinj : Function.Injective u := by intro i j hij; simpa [u] using hij
  have hind : iIndepFun (fun i : Fin (n + 1) ↦ E k i) P :=
    h.iIndepFun_holding.precomp (g := fun i : Fin (n + 1) ↦ (k, (i : ℕ))) (by
      intro i j hij
      exact Fin.ext (congrArg Prod.snd hij))
  have hgap := measure_sum_le_lt_sum_eq_hypoexpOccupancy (u := u) hind
    (fun i _ ↦ h.hasLaw_holding k i) (fun i _ ↦ by dsimp [u]; positivity) hinj.injOn hs
  have he := measure_congr (μ := P) (show
      {ω | familySize T E k (birthTime T E k 0 ω + s) ω = n + 1} =ᵐ[P]
        {ω | (∑ i ∈ range n, E k i ω) ≤ s ∧ s < ∑ i ∈ range (n + 1), E k i ω} by
    filter_upwards [ae_holding_nonneg h k] with ω hω
    exact size_succ_iff_gap T E k n s ω hω)
  rw [measureReal_def, he, hgap, yule_occupancy, ENNReal.toReal_ofReal]
  exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))) _)

private lemma geometric_eq_kendall (n : ℕ) (s : ℝ) :
    Real.exp (-s) * (1 - Real.exp (-s)) ^ n =
      MathlibExt.Probability.LinearBirthDeath.prob 1 0 s (n + 1) := by
  have hratio : (Real.exp s - 1) / Real.exp s = 1 - Real.exp (-s) := by
    rw [Real.exp_neg]
    field_simp
  simp [MathlibExt.Probability.LinearBirthDeath.prob,
    MathlibExt.Probability.LinearBirthDeath.extinctionProb,
    MathlibExt.Probability.LinearBirthDeath.geomRatio, hratio]

/-- A family in a Yule process with immigration of positive rate, observed `s ≥ 0` after its
founding, has Kendall's unit-rate pure-birth law, including zero probability of an empty family.

Sources: da Silva, Jamshidpey and Tavaré, *Another view of sequential sampling in the birth
process with immigration*, arXiv:2210.07307v2, §2, equation (1). -/
public theorem IsYuleImmigration.prob_familySize {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {θ : ℝ≥0} {T : ℕ → Ω → ℝ} {E : ℕ → ℕ → Ω → ℝ}
    (h : IsYuleImmigration θ T E P) (hθ : 0 < θ) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) (j : ℕ) :
    P.real {ω | familySize T E k (birthTime T E k 0 ω + s) ω = j} =
      MathlibExt.Probability.LinearBirthDeath.prob 1 0 s j := by
  have := h.isProbabilityMeasure hθ
  let f (ω : Ω) := familySize T E k (birthTime T E k 0 ω + s) ω
  have hf : AEMeasurable f P := by
    have heq : f = fun ω ↦ ({i : ℕ | (∑ l ∈ range i, E k l ω) ≤ s} : Set ℕ).ncard := by
      funext ω
      simp [f, familySize, birthTime]
    rw [heq]
    apply measurable_ncard.comp_aemeasurable
    apply AEMeasurable.of_mem
    intro i
    apply nullMeasurableSet_setOfPred.mp
    change NullMeasurableSet {ω | (∑ l ∈ range i, E k l ω) ≤ s} P
    have hm : AEMeasurable (fun ω ↦ ∑ l ∈ range i, E k l ω) P := by
      simpa only [← Finset.sum_apply] using
        Finset.aemeasurable_sum (range i) (fun l _ ↦ (h.hasLaw_holding k l).aemeasurable)
    exact nullMeasurableSet_le hm aemeasurable_const
  let μ := P.map f
  have : IsProbabilityMeasure μ := (hasLaw_map hf).isProbabilityMeasure_iff.mp inferInstance
  have hμ (i : ℕ) : μ.real {i} = P.real {ω | f ω = i} :=
    map_measureReal_apply_of_aemeasurable hf (measurableSet_singleton i)
  have hp (i : ℕ) : μ.real {i + 1} = MathlibExt.Probability.LinearBirthDeath.prob 1 0 s (i + 1) :=
    (hμ _).trans ((h.prob_familySize_succ hθ k i hs).trans (geometric_eq_kendall i s))
  cases j with
  | succ i => exact (hμ _).symm.trans (hp i)
  | zero =>
    have hz : MathlibExt.Probability.LinearBirthDeath.prob 1 0 s 0 = 0 := by
      simp [MathlibExt.Probability.LinearBirthDeath.prob,
        MathlibExt.Probability.LinearBirthDeath.extinctionProb]
    have hsum := MathlibExt.Probability.LinearBirthDeath.hasSum_prob
      (b := 1) (d := 0) (by norm_num) le_rfl hs
    have hsum' : HasSum (fun i : ℕ ↦ μ.real {i + 1}) 1 := by
      simp_rw [hp]
      simpa [hz] using (hasSum_nat_add_iff' 1).2 hsum
    have hbound (n : ℕ) : μ.real {0} + (∑ i ∈ range n, μ.real {i + 1}) ≤ 1 := by
      rw [add_comm, ← sum_range_succ' (fun i : ℕ ↦ μ.real {i}), sum_measureReal_singleton]
      exact (measureReal_mono (μ := μ) (Set.subset_univ _)).trans_eq probReal_univ
    have hle := le_of_tendsto (hsum'.tendsto_sum_nat.const_add (μ.real {0}))
      (Filter.Eventually.of_forall hbound)
    rw [hz, ← hμ]
    linarith [measureReal_nonneg (μ := μ) (s := {0})]

end Domains.Biology.PopulationGenetics.YuleImmigration
