/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.ClusterSetMatching
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Accumulation of bounded sets and explicit asymptotic matchings -/

open Set Metric Filter Topology

namespace ClusterSetMatchingTest

-- Jiří Lebl, Basic Analysis I, v6.3, §2.3, Exercise 2.3.9, p. 81, https://www.jirka.org/ra/.
-- The source suggests choosing distinct members. Mathlib supplies the compact-set theorem
-- directly. AccPt uses punctured neighborhoods, so membership in S is not required.
example {S : Set ℝ} (hS : S.Infinite) (hb : Bornology.IsBounded S) : ∃ a, AccPt a (𝓟 S) := by
  obtain ⟨a, _, ha⟩ := hS.exists_accPt_of_subset_isCompact
    (isCompact_of_isClosed_isBounded isClosed_closure hb.closure) subset_closure
  exact ⟨a, ha⟩

private def wave (k : ℕ) (a b : ℝ) (n : ℕ) : ℝ := if n % k = 0 then a else b

private lemma wave_mem (k : ℕ) (a b : ℝ) (n : ℕ) : wave k a b n ∈ ({a,b} : Set ℝ) := by
  unfold wave; split_ifs <;> simp

private lemma compact_wave (k : ℕ) (a b : ℝ) : IsCompact (closure (range (wave k a b))) := by
  have h : ({a,b} : Set ℝ).Finite := (finite_singleton b).insert a
  exact h.isCompact.of_isClosed_subset isClosed_closure
    (closure_minimal (range_subset_iff.mpr (wave_mem k a b)) h.isClosed)

private lemma cluster_wave {k : ℕ} (hk : 2 ≤ k) (a b : ℝ) :
    {t | MapClusterPt t atTop (wave k a b)} = {a,b} := by
  ext t; constructor
  · intro H
    have hc := H.mem_closure_of_mem ({a,b} : Set ℝ) (show _ ∈ map (wave k a b) atTop from
      (eventually_map.mpr (Eventually.of_forall (wave_mem k a b))))
    simpa only [((finite_singleton b).insert a).isClosed.closure_eq] using hc
  · rintro (rfl | ht)
    · apply mapClusterPt_iff_frequently.mpr; intro s hs
      apply frequently_atTop.mpr; intro N
      refine ⟨N*k, by nlinarith, ?_⟩; simpa [wave] using mem_of_mem_nhds hs
    · have he : t = b := ht; subst t
      apply mapClusterPt_iff_frequently.mpr; intro s hs
      apply frequently_atTop.mpr; intro N
      refine ⟨N*k+1, by nlinarith, ?_⟩
      have hm : (N*k+1) % k = 1 := by simp [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < k)]
      simpa [wave, hm] using mem_of_mem_nhds hs

private lemma pair_gap : hausdorffDist ({0,2} : Set ℝ) ({1,4} : Set ℝ) = 2 := by
  have hc : ({0,2} : Set ℝ).Finite := (finite_singleton 2).insert 0
  have hd : ({1,4} : Set ℝ).Finite := (finite_singleton 4).insert 1
  have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded (s := ({1,4} : Set ℝ))
    (t := ({0,2} : Set ℝ)) (by simp) (by simp) hd.isCompact.isBounded hc.isCompact.isBounded
  apply le_antisymm
  · apply hausdorffDist_le_of_mem_dist (by norm_num)
    · rintro x (rfl | hx)
      · exact ⟨1, by simp, by norm_num [Real.dist_eq]⟩
      · have he : x = 2 := hx; subst x; exact ⟨1, by simp, by norm_num [Real.dist_eq]⟩
    · rintro y (rfl | hy)
      · exact ⟨0, by simp, by norm_num [Real.dist_eq]⟩
      · have he : y = 4 := hy; subst y; exact ⟨2, by simp, by norm_num [Real.dist_eq]⟩
  · rw [hausdorffDist_comm]
    apply le_trans _ (infDist_le_hausdorffDist_of_mem (show (4 : ℝ) ∈ ({1,4} : Set ℝ) by simp) hfin)
    apply (le_infDist (by simp : ({0,2} : Set ℝ).Nonempty)).mpr
    rintro y (rfl | hy)
    · norm_num [Real.dist_eq]
    · have he : y = 2 := hy; subst y; norm_num [Real.dist_eq]

-- Two waves of periods two and three do not visit their low values equally often. Their
-- least matching error is two, whereas the unchanged order incurs distance four infinitely often.
example : IsLeast (range (fun e : Equiv.Perm ℕ ↦
    limsup (fun n ↦ dist (wave 2 0 2 n) (wave 3 1 4 (e n))) atTop)) 2 ∧
    ∃ᶠ n : ℕ in atTop, dist (wave 2 0 2 n) (wave 3 1 4 n) = 4 := by
  constructor
  · have H := isLeast_limsup_perm_dist _ _ (compact_wave 2 0 2) (compact_wave 3 1 4)
    simpa only [cluster_wave (by decide : 2 ≤ 2), cluster_wave (by decide : 2 ≤ 3), pair_gap]
      using H
  · apply frequently_atTop.mpr; intro N
    refine ⟨6*N+2, by omega, ?_⟩
    have h₂ : (6*N+2)%2 = 0 := by omega
    have h₃ : (6*N+2)%3 ≠ 0 := by omega
    norm_num [wave, h₂, h₃, Real.dist_eq]

-- With the same two recurring values, sufficiently small positive allowances force an
-- exact match at every index, not just a matching at vanishing distance.
example : ∃ e : Equiv.Perm ℕ, ∀ i, wave 2 0 3 i = wave 3 0 3 (e i) := by
  obtain ⟨e,h⟩ := exists_perm_dist_le_hausdorffDist_cluster _ _ (compact_wave 2 0 3)
    (compact_wave 3 0 3) (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)
  refine ⟨e, fun i ↦ ?_⟩
  have H := h i
  simp only [cluster_wave (by decide : 2 ≤ 2), cluster_wave (by decide : 2 ≤ 3),
    hausdorffDist_self_zero, infDist_zero_of_mem (wave_mem 2 0 3 i),
    infDist_zero_of_mem (wave_mem 3 0 3 (e i)), zero_add, max_self] at H
  unfold wave at H ⊢; split_ifs at H ⊢ <;> norm_num [Real.dist_eq] at *

-- At zero Hausdorff distance one gets a limiting match, not necessarily eventual equality.
example : let x := fun _ : ℕ ↦ (0 : ℝ)
    let y := fun n : ℕ ↦ 1 / ((n : ℝ) + 1)
    (∃ e : Equiv.Perm ℕ, Tendsto (fun n ↦ dist (x n) (y (e n))) atTop (𝓝 0)) ∧
      (∀ e : Equiv.Perm ℕ, ∀ n, x n ≠ y (e n)) := by
  intro x y
  have hy : Tendsto y atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have compact_of_limit (z : ℕ → ℝ) (h : Tendsto z atTop (𝓝 0)) : IsCompact (closure (range z)) :=
    h.isCompact_insert_range.of_isClosed_subset isClosed_closure
      (closure_minimal (subset_insert _ _) h.isCompact_insert_range.isClosed)
  have cl (z : ℕ → ℝ) (h : Tendsto z atTop (𝓝 0)) : {a | MapClusterPt a atTop z} = {0} := by
    ext a; constructor
    · intro ha; obtain ⟨φ,hφ,hz⟩ := ha.tendsto_subseq
      exact tendsto_nhds_unique hz (h.comp hφ.tendsto_atTop)
    · rintro rfl; exact h.mapClusterPt
  have hx : Tendsto x atTop (𝓝 0) := tendsto_const_nhds
  refine ⟨(exists_perm_dist_tendsto_zero_iff_cluster_eq x y (compact_of_limit _ hx)
    (compact_of_limit _ hy)).mpr ((cl _ hx).trans (cl _ hy).symm), ?_⟩
  intro e n; dsimp [x,y]; positivity

-- Without relative compactness both cluster sets can be empty, yet no permutation
-- brings the sequences together: integers and translated integers stay half a unit apart.
example : let x := fun n : ℕ ↦ (n : ℝ)
    let y := fun n : ℕ ↦ (n : ℝ) + 1/2
    {a | MapClusterPt a atTop x} = {b | MapClusterPt b atTop y} ∧
      ¬ ∃ e : Equiv.Perm ℕ, Tendsto (fun n ↦ dist (x n) (y (e n))) atTop (𝓝 0) := by
  intro x y
  have hx : Tendsto x atTop atTop := tendsto_natCast_atTop_atTop
  have hy : Tendsto y atTop atTop := tendsto_atTop_mono (fun n ↦ by dsimp [x,y]; linarith) hx
  have empty (z : ℕ → ℝ) (h : Tendsto z atTop atTop) : {a | MapClusterPt a atTop z} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr; intro a ha
    obtain ⟨φ,hφ,hz⟩ := ha.tendsto_subseq
    exact hz.not_tendsto (disjoint_nhds_atTop a) (h.comp hφ.tendsto_atTop)
  refine ⟨(empty x hx).trans (empty y hy).symm, ?_⟩
  rintro ⟨e,h⟩
  obtain ⟨n,hn⟩ := (h.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2)).exists
  change |(n : ℝ) - ((e n : ℝ) + 1/2)| < 1/2 at hn
  rcases le_or_gt n (e n) with H | H
  · linarith [(abs_lt.mp hn).1, show (n : ℝ) ≤ e n by exact_mod_cast H]
  · linarith [(abs_lt.mp hn).2, show (e n : ℝ) + 1 ≤ n by exact_mod_cast H]

end ClusterSetMatchingTest
