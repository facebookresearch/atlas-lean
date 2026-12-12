/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Omics.RankProduct
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.UniformOn

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Null distribution recursion and integral bounds for the rank product

This module proves the null probability, count recursion, support and integral upper bound
for nonempty ranks in
`WantedExt.Biology.RankProductIntegralBoundsWanted.rankProduct_null_recursion_integralBound`.

## Main results

* `WantedExt.Biology.RankProductIntegralBoundsWanted.rankProduct_null_recursion_integralBound`
  gives the null probability, count recursion, support and integral bound for nonempty ranks.

## References

* T. Heskes, R. Eisinga and R. Breitling, "A fast algorithm for determining bounds
  and accurate approximate p-values of the rank product statistic for replicate
  experiments", BMC Bioinformatics 15 (2014) 367, Methods, Eq (1), Theorem 1 with Eqs (2)
  and (3) (proof in Additional file 1), and the constraint after Eq (4) and Eq (5),
  https://doi.org/10.1186/s12859-014-0367-1, PMCID PMC4245829.
-/

@[expose] public section

namespace WantedExt.Biology.RankProductIntegralBoundsWanted

open Finset MeasureTheory ProbabilityTheory
open Domains.Biology.Omics.RankProduct
open scoped BigOperators ENNReal

private lemma vector_prod_bounds (n k : ℕ) (r : Fin k → ℕ)
    (hr : r ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 n)) :
    1 ≤ ∏ i, r i ∧ ∏ i, r i ≤ n ^ k := by
  have h : ∀ i, 1 ≤ r i ∧ r i ≤ n := by
    simpa only [Fintype.mem_piFinset, Finset.mem_Icc] using hr
  constructor
  · exact Finset.one_le_prod fun i _ => (h i).1
  · calc
      ∏ i, r i ≤ ∏ _ : Fin k, n := Finset.prod_le_prod (fun i _ => (h i).2)
      _ = n ^ k := by simp

private lemma count_zero (n : ℕ) (ρ : ℝ) :
    (rankProductCount n 0 ρ : ℝ) = if 1 ≤ ρ then 1 else 0 := by
  classical
  simp [rankProductCount, Fintype.piFinset_of_isEmpty]

private lemma count_below (n k : ℕ) (ρ : ℝ) (hρ : ρ < 1) :
    rankProductCount n k ρ = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro r hr
  have hp : (1 : ℝ) ≤ ((∏ i, r i : ℕ) : ℝ) := by
    exact_mod_cast (vector_prod_bounds n k r hr).1
  simp only [ite_eq_right (not_le_of_gt (hρ.trans_le hp))]

private lemma count_above (n k : ℕ) (ρ : ℝ) (hρ : (n : ℝ) ^ k ≤ ρ) :
    rankProductCount n k ρ = n ^ k := by
  classical
  have hp : ∀ r ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 n),
      ((∏ i, r i : ℕ) : ℝ) ≤ ρ := by
    intro r hr
    have h : ((∏ i, r i : ℕ) : ℝ) ≤ (n : ℝ) ^ k := by
      exact_mod_cast (vector_prod_bounds n k r hr).2
    exact h.trans hρ
  calc
    rankProductCount n k ρ = ∑ _r ∈ Fintype.piFinset
        (fun _ : Fin k => Finset.Icc 1 n), 1 := by
      apply Finset.sum_congr rfl
      intro r hr
      simp only [ite_eq_left (hp r hr)]
    _ = n ^ k := by simp

private lemma count_recursion (n k : ℕ) (ρ : ℝ) :
    rankProductCount n (k + 1) ρ =
      ∑ r ∈ Finset.Icc 1 n, rankProductCount n k (ρ / (r : ℝ)) := by
  classical
  have hs : ∑ r ∈ Fintype.piFinset (fun _ : Fin (k + 1) => Finset.Icc 1 n),
      (if ((∏ i, r i : ℕ) : ℝ) ≤ ρ then 1 else 0) =
      ∑ p ∈ (Finset.Icc 1 n) ×ˢ Fintype.piFinset
        (fun _ : Fin k => Finset.Icc 1 n),
          (if ((∏ i, (Fin.cons p.1 p.2 : Fin (k + 1) → ℕ) i : ℕ) : ℝ) ≤ ρ then 1 else 0) := by
    apply Finset.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => ℕ)).symm
    · intro r
      simp [Fintype.mem_piFinset, Fin.forall_fin_succ, Fin.consEquiv, Fin.tail]
    · intro r hr
      simp [Fin.consEquiv]
  rw [rankProductCount, hs, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro r hr
  rw [rankProductCount]
  apply Finset.sum_congr rfl
  intro v hv
  have hpos : (0 : ℝ) < r := by
    exact_mod_cast (Finset.mem_Icc.mp hr).1
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Nat.cast_mul]
  congr 1
  rw [le_div_iff₀ hpos, mul_comm]

private lemma count_short_recursion (n k : ℕ) (hn : 1 ≤ n) (ρ : ℝ) :
    rankProductCount n (k + 1) ρ = rankProductCount n k ρ +
      ∑ r ∈ Finset.Icc 2 n with ((r : ℕ) : ℝ) ≤ ρ,
        rankProductCount n k (ρ / (r : ℝ)) := by
  classical
  have hs : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [count_recursion, hs, Finset.sum_insert (by simp), Nat.cast_one, div_one]
  congr 1
  symm
  apply Finset.sum_filter_of_ne
  intro r hr hne
  by_contra hρ
  have hrpos : (0 : ℝ) < r := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (Finset.mem_Icc.mp hr).1)
  have hzero := count_below n k (ρ / r) ((div_lt_one hrpos).mpr (lt_of_not_ge hρ))
  exact hne hzero

private lemma upper_nonneg (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (ρ : ℝ) :
    0 ≤ rankProductUpperBound n k ρ := by
  induction k generalizing ρ with
  | zero => simp only [rankProductUpperBound]; split_ifs <;> simp
  | succ k ih =>
    rw [rankProductUpperBound]
    split_ifs with hρ
    · apply add_nonneg (ih ρ)
      apply intervalIntegral.integral_nonneg
      · exact le_min hρ (by exact_mod_cast hn)
      · intro r hr
        exact ih _
    · exact le_rfl

private lemma integrand_antitone (f : ℝ → ℝ) (hf : Monotone f) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (b : ℝ) : AntitoneOn (fun r => f (ρ / r)) (Set.Icc 1 b) := by
  intro x hx y hy hxy
  exact hf (div_le_div_of_nonneg_left hρ (lt_of_lt_of_le zero_lt_one hx.1) hxy)

private lemma integrand_integrable (f : ℝ → ℝ) (hf : Monotone f) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (b : ℝ) (hb : 1 ≤ b) :
    IntervalIntegrable (fun r => f (ρ / r)) volume 1 b := by
  apply AntitoneOn.intervalIntegrable
  simpa only [Set.uIcc_of_le hb] using integrand_antitone f hf ρ hρ b

private lemma upper_mono (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    Monotone (rankProductUpperBound n k) := by
  induction k with
  | zero =>
    intro x y hxy
    simp only [rankProductUpperBound]
    split_ifs with hx hy
    · exact le_rfl
    · exact False.elim (hy (hx.trans hxy))
    · exact zero_le_one
    · exact le_rfl
  | succ k ih =>
    intro x y hxy
    by_cases hx : 1 ≤ x
    · have hy := hx.trans hxy
      have hnx : (1 : ℝ) ≤ min x n := le_min hx (by exact_mod_cast hn)
      have hny : (1 : ℝ) ≤ min y n := le_min hy (by exact_mod_cast hn)
      rw [rankProductUpperBound, rankProductUpperBound, ite_eq_left hx, ite_eq_left hy]
      apply add_le_add (ih hxy)
      apply le_trans (intervalIntegral.integral_mono_on hnx
        (integrand_integrable _ ih x (zero_le_one.trans hx) _ hnx)
        (integrand_integrable _ ih y (zero_le_one.trans hy) _ hnx) ?_)
      · apply intervalIntegral.integral_mono_interval le_rfl hnx (min_le_min hxy le_rfl)
        · exact Filter.Eventually.of_forall (fun r => upper_nonneg n hn k _)
        · exact integrand_integrable _ ih y (zero_le_one.trans hy) _ hny
      · intro r hr
        exact ih (div_le_div_of_nonneg_right hxy (zero_le_one.trans hr.1))
    · rw [rankProductUpperBound, ite_eq_right hx]
      exact upper_nonneg n hn (k + 1) y

private lemma count_probability (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (ρ : ℝ) :
    Measure.pi (fun _ : Fin k => uniformOn (Set.Icc 1 n : Set ℕ))
      {r | ((∏ i, r i : ℕ) : ℝ) ≤ ρ} =
        (rankProductCount n k ρ : ℝ≥0∞) / (n : ℝ≥0∞) ^ k := by
  classical
  have : IsProbabilityMeasure (uniformOn (Set.Icc 1 n : Set ℕ)) :=
    isProbabilityMeasure_uniformOn (Set.finite_Icc 1 n) ⟨1, le_rfl, hn⟩
  let μ := Measure.pi (fun _ : Fin k => uniformOn (Set.Icc 1 n : Set ℕ))
  let S := Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 n)
  let T := S.filter (fun r => ((∏ i, r i : ℕ) : ℝ) ≤ ρ)
  have hS : μ (S : Set (Fin k → ℕ)) = 1 := by
    dsimp [μ, S]
    rw [Fintype.coe_piFinset, Measure.pi_pi]
    have hu : uniformOn (Set.Icc 1 n : Set ℕ) (Finset.Icc 1 n : Set ℕ) = 1 := by
      simpa using uniformOn_self (Set.finite_Icc 1 n) ⟨1, le_rfl, hn⟩
    simp only [hu, Finset.prod_const_one]
  have hSc : μ (S : Set (Fin k → ℕ))ᶜ = 0 := by
    rw [measure_compl S.measurableSet (by rw [hS]; exact ENNReal.one_ne_top),
      measure_univ, hS, tsub_self]
  have hT : (T : Set (Fin k → ℕ)) =
      {r | ((∏ i, r i : ℕ) : ℝ) ≤ ρ} ∩ S := by
    ext r
    simp only [T, Finset.mem_coe, Finset.mem_filter, Set.mem_inter_iff,
      Set.mem_ofPred_eq, and_comm]
  have hm : μ {r | ((∏ i, r i : ℕ) : ℝ) ≤ ρ} = μ T := by
    rw [hT, measure_inter_conull hSc]
  have hc : T.card = rankProductCount n k ρ := by
    simp only [T, S, rankProductCount, Finset.sum_boole, Nat.cast_id]
  have hatom : ∀ r ∈ T, μ {r} = 1 / (n : ℝ≥0∞) ^ k := by
    intro r hr
    have hrS := (Finset.mem_filter.mp hr).1
    have hu : ∀ i : Fin k, uniformOn (Set.Icc 1 n : Set ℕ) {r i} =
        1 / (n : ℝ≥0∞) := by
      intro i
      have hi : r i ∈ Finset.Icc 1 n := Fintype.mem_piFinset.mp hrS i
      simpa [Finset.inter_singleton_of_mem hi] using
        (uniformOn_apply_finset (s := Finset.Icc 1 n) (t := {r i}))
    dsimp [μ]
    rw [Measure.pi_singleton]
    simp only [hu, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div, ENNReal.inv_pow]
  change μ _ = _
  rw [hm, ← sum_measure_singleton]
  calc
    ∑ r ∈ T, μ {r} = ∑ _r ∈ T, 1 / (n : ℝ≥0∞) ^ k :=
      Finset.sum_congr rfl hatom
    _ = (rankProductCount n k ρ : ℝ≥0∞) / (n : ℝ≥0∞) ^ k := by
      simp [hc, div_eq_mul_inv]

private lemma count_le_upper (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (ρ : ℝ) :
    (rankProductCount n k ρ : ℝ) ≤ rankProductUpperBound n k ρ := by
  classical
  induction k generalizing ρ with
  | zero => rw [count_zero, rankProductUpperBound]
  | succ k ih =>
    by_cases hρ : 1 ≤ ρ
    · let m := min n ⌊ρ⌋₊
      have hm : 1 ≤ m := le_min hn
        ((Nat.le_floor_iff (zero_le_one.trans hρ)).mpr
          (by simpa only [Nat.cast_one] using hρ))
      have hmρ : (m : ℝ) ≤ min ρ n := by
        apply le_min
        · exact (Nat.cast_le.mpr (min_le_right n ⌊ρ⌋₊)).trans
            (Nat.floor_le (zero_le_one.trans hρ))
        · exact_mod_cast min_le_left n ⌊ρ⌋₊
      have hmin : (1 : ℝ) ≤ min ρ n := le_min hρ (by exact_mod_cast hn)
      have hs : {r ∈ Finset.Icc 2 n | (r : ℕ) ≤ (⌊ρ⌋₊ : ℕ)} = Finset.Icc 2 m := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_Icc]
        dsimp [m]
        omega
      have hfilter : {r ∈ Finset.Icc 2 n | ((r : ℕ) : ℝ) ≤ ρ} = Finset.Icc 2 m := by
        simpa only [← Nat.le_floor_iff (zero_le_one.trans hρ)] using hs
      have hsum : ∑ r ∈ Finset.Icc 2 m, rankProductUpperBound n k (ρ / (r : ℝ)) =
          ∑ i ∈ Finset.Ico 1 m, rankProductUpperBound n k (ρ / ((i + 1 : ℕ) : ℝ)) := by
        have hi : Finset.Ico (1 + 1) (m + 1) = Finset.Icc 2 m := by
          ext r
          simp only [Finset.mem_Ico, Finset.mem_Icc]
          omega
        simpa only [hi, add_comm] using (Finset.sum_Ico_add
          (fun r : ℕ => rankProductUpperBound n k (ρ / (r : ℝ))) 1 m 1).symm
      have hmono := upper_mono n hn k
      have hanti := integrand_antitone _ hmono ρ (zero_le_one.trans hρ) (m : ℝ)
      rw [count_short_recursion n k hn, hfilter, Nat.cast_add, Nat.cast_sum,
        rankProductUpperBound, ite_eq_left hρ]
      apply add_le_add (ih ρ)
      calc
        ∑ r ∈ Finset.Icc 2 m, (rankProductCount n k (ρ / (r : ℝ)) : ℝ) ≤
            ∑ r ∈ Finset.Icc 2 m, rankProductUpperBound n k (ρ / (r : ℝ)) :=
          Finset.sum_le_sum (fun r hr => ih _)
        _ ≤ ∫ r in (1 : ℝ)..(m : ℝ), rankProductUpperBound n k (ρ / r) := by
          rw [hsum]
          simpa only [Nat.cast_one] using AntitoneOn.sum_le_integral_Ico hm
            (by simpa only [Nat.cast_one] using hanti)
        _ ≤ ∫ r in (1 : ℝ)..min ρ (n : ℝ), rankProductUpperBound n k (ρ / r) := by
          apply intervalIntegral.integral_mono_interval le_rfl (by exact_mod_cast hm) hmρ
          · exact Filter.Eventually.of_forall (fun r => upper_nonneg n hn k _)
          · exact integrand_integrable _ hmono ρ (zero_le_one.trans hρ) _ hmin
    · rw [count_below n (k + 1) ρ (lt_of_not_ge hρ), rankProductUpperBound,
        ite_eq_right hρ, Nat.cast_zero]

/-- Null distribution recursion and integral upper bound for the rank product.

Let `n ≥ 1` (`hn`). For a natural `k` and real `ρ`, `rankProductCount n k ρ` is `G_k(ρ)`:
the number of rank vectors in `{1, …, n}^k` whose product is at most `ρ`, as a sum over
`Fintype.piFinset` of the `Θ(ρ - prod)` indicators, unfolding to the page's nested sums.
`rankProductUpperBound n k ρ` is `Gbar_k(ρ)`: `Θ(ρ - 1)` at `k = 0`, `0` for `ρ < 1`, and
`Gbar_{k-1}(ρ) + ∫_1^min(ρ,n) Gbar_{k-1}(ρ/r) dr` for `ρ ≥ 1` at `k ≥ 1`, with the
oriented `intervalIntegral`.

Then: under the product of `k` uniform laws on `{1, …, n}` (the joint law of `k`
independent null ranks), the rank product is at most `ρ` with probability `G_k(ρ)/n^k`;
`G_0(ρ) = Θ(ρ - 1) = Gbar_0(ρ)`; `G_k(ρ) = 0` for `ρ < 1` and `n^k` for `ρ ≥ n^k`;
splitting off the first rank gives `G_{k+1}(ρ) = ∑_{r=1}^n G_k(ρ/r)` and the
`G_k(ρ) + ∑_{2 ≤ r ≤ min(ρ,n)} G_k(ρ/r)` form; and for every `k` and `ρ ≤ n^k`,
`G_k(ρ) ≤ Gbar_k(ρ)`. `hn` states the source's nonempty-rank-set convention.

Source: T. Heskes, R. Eisinga and R. Breitling, "A fast algorithm for determining bounds
and accurate approximate p-values of the rank product statistic for replicate
experiments", BMC Bioinformatics 15 (2014) 367, Methods, Eq (1), Theorem 1 with Eqs (2)
and (3) (proof in Additional file 1), and the constraint after Eq (4) and Eq (5),
https://doi.org/10.1186/s12859-014-0367-1, PMCID PMC4245829. Only the upper bound
(Eq (2)) is stated here. -/
public theorem rankProduct_null_recursion_integralBound
    (n : ℕ) (hn : 1 ≤ n) :
    (∀ (k : ℕ) (ρ : ℝ), Measure.pi (fun _ : Fin k => uniformOn (Set.Icc 1 n : Set ℕ))
        {r | ((∏ i, r i : ℕ) : ℝ) ≤ ρ} =
        (rankProductCount n k ρ : ℝ≥0∞) / (n : ℝ≥0∞) ^ k) ∧
    (∀ ρ : ℝ, (rankProductCount n 0 ρ : ℝ) = if 1 ≤ ρ then 1 else 0) ∧
    (∀ ρ : ℝ, rankProductUpperBound n 0 ρ = (rankProductCount n 0 ρ : ℝ)) ∧
    (∀ (k : ℕ) (ρ : ℝ), ρ < 1 → rankProductCount n k ρ = 0) ∧
    (∀ (k : ℕ) (ρ : ℝ), (n : ℝ) ^ k ≤ ρ → rankProductCount n k ρ = n ^ k) ∧
    (∀ (k : ℕ) (ρ : ℝ), rankProductCount n (k + 1) ρ =
        ∑ r ∈ Finset.Icc 1 n, rankProductCount n k (ρ / (r : ℝ))) ∧
    (∀ (k : ℕ) (ρ : ℝ), rankProductCount n (k + 1) ρ = rankProductCount n k ρ +
        ∑ r ∈ Finset.Icc 2 n with ((r : ℕ) : ℝ) ≤ ρ, rankProductCount n k (ρ / (r : ℝ))) ∧
    (∀ (k : ℕ) (ρ : ℝ), ρ ≤ (n : ℝ) ^ k →
        (rankProductCount n k ρ : ℝ) ≤ rankProductUpperBound n k ρ)
    := by
  refine ⟨count_probability n hn, count_zero n, ?_, count_below n, count_above n,
    count_recursion n, (fun k => count_short_recursion n k hn), ?_⟩
  · intro ρ
    rw [count_zero, rankProductUpperBound]
  · intro k ρ _hρ
    exact count_le_upper n hn k ρ

end WantedExt.Biology.RankProductIntegralBoundsWanted
