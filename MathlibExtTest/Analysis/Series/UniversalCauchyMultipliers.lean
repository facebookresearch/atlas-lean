/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Series.UniversalCauchyMultipliers
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-! # Absolute convergence, finite-horizon gain and conditional partners -/

open Filter Finset Topology AdditiveCombinatorics RealSeries
open MathlibExt.Analysis.Series.RiemannRearrangementWanted

namespace UniversalCauchyMultipliersTest

-- Jiří Lebl, Basic Analysis I, v6.3, §2.6, Exercise 2.6.2, p. 110, https://www.jirka.org/ra/.
-- The product is the finite convolution at each index, not pointwise multiplication.
example (a b : ℕ → ℝ) (ha : Summable (fun i ↦ |a i|)) (hb : Summable (fun i ↦ |b i|)) :
    Summable (fun n ↦ |sumConv a b n|) := by
  simpa only [sumConv_apply, Real.norm_eq_abs] using
    summable_norm_sum_mul_range_of_summable_norm (f := a) (g := b) ha hb

private def kernel (n : ℕ) : ℝ := if n = 0 then -2 else if n = 1 then 3 else if n = 2 then -4 else 0
private def partner : ℕ → ℝ
  | 0 => -1
  | 1 => 2
  | 2 => -2
  | 3 => 1
  | _ => 0

-- At horizon 2 the reversed signs give partial sums −1,+1,−1, then 0 forever.
-- The product partial sum is 9, not the absolute sum |−2+3−4| of the kernel prefix.
example : IsGreatest {v : ℝ | ∃ b : ℕ → ℝ, OrderedHasSum b 0 ∧ (∀ k, |∑ i ∈ range k, b i| ≤ 1) ∧
    v = |∑ j ∈ range 3, sumConv kernel b j|} 9 ∧
    OrderedHasSum partner 0 ∧ (∀ k, |∑ i ∈ range k, partner i| ≤ 1) ∧
    ∑ j ∈ range 3, sumConv kernel partner j = 9 := by
  have hm : ∑ i ∈ range 3, |kernel i| = 9 := by norm_num [sum_range_succ, kernel]
  have ht (k : ℕ) (hk : 4 ≤ k) : ∑ i ∈ range k, partner i = 0 := by
    induction k, hk using Nat.le_induction with
    | base => norm_num [sum_range_succ, partner]
    | succ k hk ih =>
      rw [sum_range_succ, ih]; obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      simp [Nat.add_comm 4 j, partner]
  refine ⟨hm ▸ isGreatest_abs_partial_sumConv kernel 2, ?_, ?_, ?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 4] with k hk; exact (ht k hk).symm
  · intro k; by_cases hk : 4 ≤ k
    · simp [ht k hk]
    · interval_cases k <;> norm_num [sum_range_succ, partner]
  · norm_num [sum_range_succ, sumConv_apply, kernel, partner]

-- An absolutely summable geometric factor is universal even for inputs that converge only in order.
example (b : ℕ → ℝ) (B : ℝ) (hb : OrderedHasSum b B) :
    ∃ C, OrderedHasSum (sumConv (fun n ↦ (-(1/2 : ℝ)) ^ n) b) C := by
  apply (summable_abs_iff_universal_sumConv _).mp _ b ⟨B,hb⟩
  exact (summable_geometric_of_abs_lt_one (by norm_num : |-(1/2 : ℝ)| < 1)).abs

-- The alternating geometric factor has total absolute mass 2. This is its least
-- uniform gain, not merely a sufficient bound obtained from the triangle inequality.
example : let a := fun n : ℕ ↦ (-(1/2 : ℝ)) ^ n
    IsLeast {C : ℝ | ∀ b : ℕ → ℝ, OrderedHasSum b 0 → (∀ k, |∑ i ∈ range k, b i| ≤ 1) →
      ∀ n, |∑ j ∈ range n, sumConv a b j| ≤ C} 2 := by
  intro a
  have h := isLeast_uniform_partial_sumConv_bound (a := a)
    (summable_geometric_of_abs_lt_one (by norm_num : |-(1/2 : ℝ)| < 1)).abs
  have H : (∑' i, |a i|) = 2 := by
    simp only [a, abs_pow, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
    rw [tsum_geometric_of_abs_lt_one (by norm_num : |(1/2 : ℝ)| < 1)]; norm_num
  rwa [H] at h

-- An alternating conditionally convergent factor has a *single* zero-sum partner
-- giving unbounded partial sums. That partner cannot itself be absolutely summable.
example : ∃ b : ℕ → ℝ, OrderedHasSum b 0 ∧ ¬ Summable (fun i ↦ |b i|) ∧
    ∀ M : ℝ, ∃ k, M < |∑ i ∈ range k, sumConv alternatingInvSqrt b i| := by
  obtain ⟨⟨A,hA⟩,ha⟩ := alternatingInvSqrt_conditionally_convergent
  obtain ⟨b,hb,hu⟩ := exists_zero_sum_unbounded_sumConv ha
  refine ⟨b,hb,fun h ↦ ?_,hu⟩
  have H := orderedHasSum_sumConv hA hb (Or.inr h)
  obtain ⟨M,hM⟩ := H.abs.bddAbove_range
  obtain ⟨k,hk⟩ := hu M
  exact hk.not_ge (hM (Set.mem_range_self k))

-- At the first horizon only the zeroth coefficient matters, including for the zero kernel.
example (a : ℕ → ℝ) : IsGreatest {v : ℝ | ∃ b : ℕ → ℝ, OrderedHasSum b 0 ∧
    (∀ k, |∑ i ∈ range k, b i| ≤ 1) ∧ v = |sumConv a b 0|} |a 0| := by
  simpa only [zero_add, sum_range_one] using isGreatest_abs_partial_sumConv a 0

end UniversalCauchyMultipliersTest
