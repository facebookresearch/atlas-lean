/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.NestedHausdorffLimits
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Common points, tail tests, and slow Hausdorff convergence -/

open Set Filter Metric Topology TopologicalSpace

namespace NestedHausdorffLimitsTest

-- Lebl I v6.3, §7.4, Exercise 7.4.10, p. 286. The book assumes ambient completeness;
-- Mathlib's intersection lemma does not need it.
example {X : Type*} [MetricSpace X] [CompleteSpace X] (K : ℕ → Set X)
    (h : ∀ n, K (n + 1) ⊆ K n) (hc : ∀ n, IsCompact (K n)) (hn : ∀ n, (K n).Nonempty) :
    (⋂ n, K n).Nonempty := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      K h hn (hc 0) (fun n ↦ (hc n).isClosed)

-- A bound for a whole tail is necessary and sufficient for the same final error bound.
example {X : Type*} [MetricSpace X] (K : ℕ → NonemptyCompacts X) (h : Antitone K) (n : ℕ) (e : ℝ) :
    hausdorffDist (K n) (⋂ j, (K j : Set X)) ≤ e ↔ ∀ j ≥ n, dist (K n) (K j) ≤ e := by
  have H := isLUB_tail_dist_to_compact_intersection K h n
  exact ⟨fun hb j hj ↦ (H.1 (mem_image_of_mem _ hj)).trans hb,
    fun hh ↦ H.2 (fun _ ⟨j, hj, he⟩ ↦ he ▸ hh j hj)⟩

-- The directed-index version also applies in the incomplete space ℚ, for indices finite
-- subsets ordered by inclusion, not just for linearly ordered sequences.
example (K : Finset ℕ → NonemptyCompacts ℚ) (h : Antitone K) :
    ∃ L : NonemptyCompacts ℚ, (L : Set ℚ) = ⋂ i, (K i : Set ℚ) ∧ Tendsto K atTop (𝓝 L) :=
  exists_hausdorff_limit_iInter_of_antitone K h

-- No prescribed finite stage forces even a reduction from error one to error one-half.
example (N : ℕ) : ∃ K : ℕ → NonemptyCompacts ℝ, Antitone K ∧ (⋂ n, (K n : Set ℝ)) = {0} ∧
    hausdorffDist (K 0 : Set ℝ) {0} = 1 ∧ hausdorffDist (K N : Set ℝ) {0} = 1 ∧
      ∀ n > N, hausdorffDist (K n : Set ℝ) {0} = 0 := by
  let r (n : ℕ) : ℝ := if n ≤ N then 1 else 0
  have hmono : Antitone r := by
    intro i j hij
    by_cases h : j ≤ N
    · simp [r, h, hij.trans h]
    · simp [r, h]; split <;> norm_num
  have hlim : Tendsto r atTop (𝓝 0) := tendsto_const_nhds.congr' <|
    (eventually_gt_atTop N).mono fun n hn ↦ by simp [r, hn.not_ge]
  obtain ⟨K, hK, he, hr⟩ := (exists_nested_real_compacts_error_iff r).mpr
    ⟨fun n ↦ by dsimp [r]; split <;> norm_num, hmono, hlim⟩
  exact ⟨K, hK, he, by simpa [r] using hr 0, by simpa [r] using hr N,
    fun n hn ↦ by simpa [r, hn.not_ge] using hr n⟩

-- Nonnegativity and monotonicity alone do not suffice: a constant positive error is impossible.
example : ¬ ∃ K : ℕ → NonemptyCompacts ℝ, Antitone K ∧ (⋂ n, (K n : Set ℝ)) = {0} ∧
    ∀ n, hausdorffDist (K n : Set ℝ) {0} = 1 := by
  intro h
  have ht := ((exists_nested_real_compacts_error_iff (fun _ ↦ 1)).mp h).2.2
  exact one_ne_zero (tendsto_const_nhds_iff.mp ht)

-- Compactness matters: a descending sequence of nonempty closed rays can have empty intersection.
example : (∀ n : ℕ, (Ici (n : ℝ)).Nonempty ∧ IsClosed (Ici (n : ℝ))) ∧
    Antitone (fun n : ℕ ↦ Ici (n : ℝ)) ∧ (⋂ n : ℕ, Ici (n : ℝ)) = ∅ := by
  refine ⟨fun n ↦ ⟨⟨n, le_rfl⟩, isClosed_Ici⟩,
    fun i j hij ↦ Ici_subset_Ici.mpr (by exact_mod_cast hij), eq_empty_iff_forall_notMem.mpr ?_⟩
  intro x hx
  obtain ⟨n, hn⟩ := exists_nat_gt x
  exact hn.not_ge (mem_iInter.mp hx n)

end NestedHausdorffLimitsTest
