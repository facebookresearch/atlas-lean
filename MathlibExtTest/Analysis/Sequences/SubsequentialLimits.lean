/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Sequences.SubsequentialLimits

/-! # Tests for subsequential limits on the alternating zero-one sequence -/

open Filter Set Topology

namespace SubsequentialLimitsTest

private def u (n : ℕ) : ℝ := if Even n then 0 else 1

private lemma bounds (n : ℕ) : 0 ≤ u n ∧ u n ≤ 1 := by
  unfold u
  split <;> norm_num

private lemma lo : BddBelow (range u) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact (bounds n).1⟩

private lemma hi : BddAbove (range u) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact (bounds n).2⟩

private def ev (k : ℕ) := 2 * k
private def od (k : ℕ) := 2 * k + 1

private lemma ev_mono : StrictMono ev := by intro i j hij; dsimp [ev]; omega
private lemma od_mono : StrictMono od := by intro i j hij; dsimp [od]; omega

private lemma ev_zero : Tendsto (u ∘ ev) atTop (𝓝 0) := by
  simp [Function.comp_def, u, ev]

private lemma od_one : Tendsto (u ∘ od) atTop (𝓝 1) := by
  simp [Function.comp_def, u, od]

private lemma low_limit : liminf u atTop = 0 := by
  apply le_antisymm
  · apply liminf_le_of_frequently_le _ lo.isBoundedUnder_of_range
    exact frequently_atTop.mpr fun n ↦ ⟨2 * n, by omega, by simp [u]⟩
  · exact le_liminf_of_le hi.isBoundedUnder_of_range.isCoboundedUnder_ge
      (.of_forall fun n ↦ (bounds n).1)

private lemma high_limit : limsup u atTop = 1 := by
  apply le_antisymm
  · exact limsup_le_of_le lo.isBoundedUnder_of_range.isCoboundedUnder_le
      (.of_forall fun n ↦ (bounds n).2)
  · apply le_limsup_of_frequently_le _ hi.isBoundedUnder_of_range
    exact frequently_atTop.mpr fun n ↦ ⟨2 * n + 1, by omega, by simp [u]⟩

-- The attaining selectors supplied by the theorem cannot be the same map here.
example : ∃ i j : ℕ → ℕ, StrictMono i ∧ StrictMono j ∧ i ≠ j ∧
    Tendsto (u ∘ i) atTop (𝓝 0) ∧ Tendsto (u ∘ j) atTop (𝓝 1) := by
  obtain ⟨⟨i, hi', h₀⟩, ⟨j, hj, h₁⟩⟩ := Real.exists_subseq_tendsto_liminf_and_limsup lo hi
  rw [low_limit] at h₀
  rw [high_limit] at h₁
  refine ⟨i, j, hi', hj, ?_, h₀, h₁⟩
  rintro rfl
  exact zero_ne_one (tendsto_nhds_unique h₀ h₁)

-- Concrete representatives: evens attain the lower limit, odds the upper limit.
example : (StrictMono ev ∧ Tendsto (u ∘ ev) atTop (𝓝 (liminf u atTop))) ∧
    (StrictMono od ∧ Tendsto (u ∘ od) atTop (𝓝 (limsup u atTop))) := by
  rw [low_limit, high_limit]
  exact ⟨⟨ev_mono, ev_zero⟩, od_mono, od_one⟩

-- The chain for the even subsequence reads 0 ≤ 0 ≤ 0 ≤ 1.
example : (0 : ℝ) ≤ liminf (u ∘ ev) atTop ∧
    liminf (u ∘ ev) atTop ≤ limsup (u ∘ ev) atTop ∧ limsup (u ∘ ev) atTop ≤ 1 := by
  simpa only [low_limit, high_limit] using Real.subseq_liminf_limsup_bounds lo hi ev_mono

example : liminf (u ∘ ev) atTop = 0 ∧ limsup (u ∘ ev) atTop = 0 :=
  ⟨ev_zero.liminf_eq, ev_zero.limsup_eq⟩

example : ¬ Tendsto u atTop (𝓝 0) := by
  intro h
  exact one_ne_zero ((Real.tendsto_iff_all_subseq_limits_eq lo hi).mp h od od_mono 1 od_one)

-- Conversely, the criterion certifies convergence on the even indices alone.
example : Tendsto (u ∘ ev) atTop (𝓝 0) := by
  have hs : range (u ∘ ev) ⊆ range u := range_comp_subset_range _ _
  apply (Real.tendsto_iff_all_subseq_limits_eq (lo.mono hs) (hi.mono hs)).mpr
  intro i _ b hb
  have hz : Tendsto ((u ∘ ev) ∘ i) atTop (𝓝 0) := by simp [Function.comp_def, u, ev]
  exact tendsto_nhds_unique hb hz

end SubsequentialLimitsTest
