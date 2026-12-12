/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import MathlibExt.Combinatorics.Enumerative.RationallyWeightedBinomialSums
import MathlibExt.Probability.Statistics.WaldInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Collecting all coupon types

A collection is incomplete precisely when some type is still missing. The union bound
on those events gives the upper tail. Inclusion–exclusion gives the exact tail as a
finite sum of geometric sequences; summing these and applying Finkel's binomial identity
gives the mean.
-/

open Finset MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory.CouponCollector

variable {Ω : Type*} {n : ℕ}

/-- **Time to collect every coupon.** For a sequence of draws from $n$ types, the collection
time is the least number $t$ of draws among which every type occurs, or $\infty$ if no such
$t$ exists.

Levin and Peres, with Wilmer, *Markov Chains and Mixing Times*, 2nd ed.,
[§2.2, Proposition 2.3, p. 22](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=38). -/
@[expose] public noncomputable def collectionTime (X : ℕ → Ω → Fin n) : Ω → ℕ∞ :=
  hittingAfter (fun t ω ↦ (range t).image (fun i ↦ X i ω)) {univ} 0

private lemma time_le_iff (X : ℕ → Ω → Fin n) (t : ℕ) (ω : Ω) :
    collectionTime X ω ≤ t ↔ ∀ a, ∃ i < t, X i ω = a := by
  refine (hittingAfter_le_iff (u := fun j ω ↦ (range j).image (fun i ↦ X i ω))
    (s := {univ}) (n := 0) (i := t) (ω := ω)).trans ?_
  simp only [Set.mem_Icc, zero_le, true_and, Set.mem_singleton_iff,
    eq_univ_iff_forall, mem_image, mem_range]
  constructor
  · rintro ⟨j, hj, h⟩ a
    obtain ⟨i, hi, ha⟩ := h a
    exact ⟨i, hi.trans_le hj, ha⟩
  · exact fun h ↦ ⟨t, le_rfl, h⟩

private def missing (X : ℕ → Ω → Fin n) (t : ℕ) (a : Fin n) : Set Ω :=
  ⋂ i ∈ range t, X i ⁻¹' ({a}ᶜ : Set (Fin n))

private lemma tail_eq (X : ℕ → Ω → Fin n) (t : ℕ) :
    {ω | (t : ℕ∞) < collectionTime X ω} = ⋃ a, missing X t a := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, missing, Set.mem_iInter, Set.mem_preimage,
    Set.mem_compl_iff, Set.mem_singleton_iff, mem_range]
  rw [← not_le, time_le_iff]
  push Not
  rfl

variable [MeasurableSpace Ω] {μ : Measure Ω}
variable {X : ℕ → Ω → Fin n}

private lemma measurableSet_missing (hX : ∀ i, Measurable (X i)) (t : ℕ) (a : Fin n) :
    MeasurableSet (missing X t a) :=
  MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
    (hX i) (measurableSet_singleton a).compl

private lemma prob_missing_inter (hX : ∀ i, MeasurePreserving (X i) μ (uniformOn Set.univ))
    (hi : iIndepFun X μ) (t : ℕ) (s : Finset (Fin n)) :
    μ.real (⋂ a ∈ s, missing X t a) = ((n - (s.card : ℝ)) / n) ^ t := by
  have hset : (⋂ a ∈ s, missing X t a) = ⋂ i ∈ range t, X i ⁻¹' (↑sᶜ : Set (Fin n)) := by
    ext ω
    simp only [missing, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff,
      Set.mem_singleton_iff, mem_coe, mem_compl]
    constructor
    · intro h i hi ha
      exact h _ ha i hi rfl
    · intro h a ha i hi hia
      exact h i hi (hia ▸ ha)
  rw [hset, measureReal_def, hi.measure_inter_preimage_eq_mul (range t)
    (fun _ _ ↦ sᶜ.measurableSet), ENNReal.toReal_prod]
  simp_rw [fun i ↦ (hX i).measure_preimage sᶜ.measurableSet.nullMeasurableSet]
  simp only [uniformOn_univ, Measure.count_apply_finset, card_compl,
    Fintype.card_fin, ENNReal.toReal_div, ENNReal.toReal_natCast, prod_const, card_range,
    Nat.cast_sub (show s.card ≤ n by simpa using s.card_le_univ)]

private lemma prob_tail (hX : ∀ i, MeasurePreserving (X i) μ (uniformOn Set.univ))
    (hi : iIndepFun X μ) (t : ℕ) :
    μ.real {ω | (t : ℕ∞) < collectionTime X ω} =
      ∑ s ∈ (univ : Finset (Fin n)).powerset with s.Nonempty,
        (-1 : ℝ) ^ (s.card + 1) * ((n - (s.card : ℝ)) / n) ^ t := by
  have := hi.isProbabilityMeasure
  rw [tail_eq]
  simpa [prob_missing_inter hX hi] using
    (measureReal_biUnion_eq_sum_powerset (μ := μ) (t := (univ : Finset (Fin n)))
      (s := missing X t) (fun a _ ↦ measurableSet_missing (fun i ↦ (hX i).measurable) t a))

private lemma harmonic_powerset (n : ℕ) :
    ∑ s ∈ (univ : Finset (Fin n)).powerset, (-1 : ℝ) ^ (s.card - 1) / s.card = harmonic n := by
  rw [sum_powerset_apply_card (fun k ↦ (-1 : ℝ) ^ (k - 1) / k), card_univ, Fintype.card_fin,
    range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ n), Nat.succ_eq_add_one,
    Ico_add_one_right_eq_Icc]
  simp only [Nat.cast_zero, div_zero, smul_zero, zero_add, nsmul_eq_mul]
  have h := congrArg (fun x : ℚ ↦ (x : ℝ)) (MetaMathlibExt.sum_neg_one_pow_choose_div_eq_harmonic n)
  push_cast at h
  rw [← h]
  exact sum_congr rfl fun i _ ↦ by ring

private lemma hasSum_tail [NeZero n]
    (hX : ∀ i, MeasurePreserving (X i) μ (uniformOn Set.univ)) (hi : iIndepFun X μ) :
    HasSum (fun t : ℕ ↦ μ.real {ω | (t : ℕ∞) < collectionTime X ω}) (n * (harmonic n : ℝ)) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  simp_rw [prob_tail hX hi]
  have term (s : Finset (Fin n)) (hs : s.Nonempty) :
      HasSum (fun t : ℕ ↦ (-1 : ℝ) ^ (s.card + 1) * ((n - (s.card : ℝ)) / n) ^ t)
        ((n : ℝ) * ((-1) ^ (s.card - 1) / s.card)) := by
    have hc : (0 : ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
    have hle : (s.card : ℝ) ≤ n := by exact_mod_cast (show s.card ≤ n by simpa using s.card_le_univ)
    have h := (hasSum_geometric_of_lt_one (div_nonneg (sub_nonneg.mpr hle) hn.le)
      ((div_lt_one hn).mpr (by linarith : (n : ℝ) - s.card < n))).mul_left ((-1 : ℝ) ^ (s.card + 1))
    convert h using 1
    have he : s.card + 1 = s.card - 1 + 2 := by have := card_pos.mpr hs; omega
    have hden : 1 - ((n : ℝ) - s.card) / n = s.card / n := by field_simp; ring
    rw [he, pow_add, hden, inv_div]
    norm_num
    ring
  convert hasSum_sum (s := (univ : Finset (Fin n)).powerset.filter Finset.Nonempty)
    (fun s hs ↦ term s (mem_filter.1 hs).2) using 1
  rw [← mul_sum, ← harmonic_powerset]
  congr 1
  symm
  apply sum_filter_of_ne
  intro s _
  contrapose!
  rintro rfl
  simp

/-- **Expected coupon collection time.** For independent draws, each uniform on $n\ge1$ coupon
types, the expected number of draws until every type has appeared is $nH_n$, where
$H_n=\sum_{j=1}^n 1/j$. The waiting time is infinite on paths that never collect all types.

Levin and Peres, with Wilmer, *Markov Chains and Mixing Times*, 2nd ed.,
[§2.2, Proposition 2.3, p. 22](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=38). -/
public theorem lintegral_collectionTime [NeZero n]
    (hX : ∀ i, MeasurePreserving (X i) μ (uniformOn Set.univ)) (hi : iIndepFun X μ) :
    ∫⁻ ω, (collectionTime X ω).toENNReal ∂μ = ENNReal.ofReal (n * (harmonic n : ℝ)) := by
  have := hi.isProbabilityMeasure
  let A (t : ℕ) := {ω | (t : ℕ∞) < collectionTime X ω}
  have hA (t : ℕ) : MeasurableSet (A t) := by
    dsimp only [A]
    rw [tail_eq]
    exact MeasurableSet.iUnion (measurableSet_missing (fun i ↦ (hX i).measurable) t)
  refine (MeasureTheory.lintegral_enat_eq_tsum μ (T := collectionTime X) hA).trans ?_
  have hsum := hasSum_tail hX hi
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum.summable]
  exact tsum_congr fun t ↦ (ofReal_measureReal (μ := μ) (s := A t)).symm

/-- **Upper tail of the coupon collection time.** For independent uniform draws from $n\ge1$
types, let $\tau$ be the number of draws until all types have appeared. For every real $c>0$,
$\mathbb P(\tau>\lceil n\log n+cn\rceil)\le e^{-c}$.

Levin and Peres, with Wilmer, *Markov Chains and Mixing Times*, 2nd ed.,
[§2.2, Proposition 2.4, p. 23, (2.7)](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=39).
The restriction $c>0$ is the parameter range of the proposition. -/
public theorem prob_collectionTime_gt_ceil [NeZero n]
    (hX : ∀ i, MeasurePreserving (X i) μ (uniformOn Set.univ)) (hi : iIndepFun X μ)
    (c : ℝ) (_hc : 0 < c) :
    μ.real {ω | (⌈n * Real.log n + c * n⌉₊ : ℕ∞) < collectionTime X ω} ≤ Real.exp (-c) := by
  let t := ⌈n * Real.log n + c * n⌉₊
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (NeZero.one_le (n := n))
  have hmiss (a : Fin n) : μ.real (missing X t a) = (((n : ℝ) - 1) / n) ^ t := by
    simpa using prob_missing_inter hX hi t {a}
  have hbase : ((n : ℝ) - 1) / n ≤ Real.exp (-(n : ℝ)⁻¹) := by
    convert Real.add_one_le_exp (-(n : ℝ)⁻¹) using 1
    field_simp
    ring
  have ht : -(t : ℝ) / n ≤ -(Real.log n + c) := by
    rw [div_le_iff₀ hn]
    have h := Nat.le_ceil (n * Real.log n + c * n)
    dsimp [t]
    linarith
  rw [tail_eq]
  calc
    _ ≤ ∑ a, μ.real (missing X t a) := measureReal_iUnion_fintype_le _
    _ = (n : ℝ) * (((n : ℝ) - 1) / n) ^ t := by simp [hmiss]
    _ ≤ (n : ℝ) * Real.exp (-(n : ℝ)⁻¹) ^ t := by gcongr
    _ = (n : ℝ) * Real.exp (-(t : ℝ) / n) := by rw [← Real.exp_nat_mul]; congr 2; ring
    _ ≤ (n : ℝ) * Real.exp (-(Real.log n + c)) := by gcongr
    _ = Real.exp (-c) := by
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hn]
      field_simp

end ProbabilityTheory.CouponCollector
