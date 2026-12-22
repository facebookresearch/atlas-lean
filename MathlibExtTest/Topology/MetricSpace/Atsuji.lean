/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.Atsuji
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

open Atsuji Metric Set Filter Topology

namespace AtsujiTest

noncomputable section

private def r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
private lemma pos (n : ℕ) : 0 < r n := by unfold r; positivity
private lemma rl : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

-- Taking reciprocals sends the punctured sequence into the uniformly separated positive integers.
private lemma reciprocal_discrete : DiscreteTopology (range r) := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  rintro ⟨_, n, rfl⟩
  apply isOpen_iff_mem_nhds.mpr
  rintro _ (rfl : _ = _)
  have hc : ContinuousAt (fun x : range r ↦ (x.val)⁻¹) ⟨r n, mem_range_self n⟩ :=
    continuous_subtype_val.continuousAt.inv₀ (pos n).ne'
  filter_upwards [hc.preimage_mem_nhds (ball_mem_nhds _ one_pos)] with y hy
  obtain ⟨m, hm⟩ := y.prop
  have hdist : dist (m : ℝ) n < 1 := by
    change dist (y.val)⁻¹ (r n)⁻¹ < 1 at hy
    simpa [← hm, r] using hy
  have he : m = n := by
    by_contra hn; exact (Nat.pairwise_one_le_dist hn).not_gt ((Nat.dist_cast_real m n) ▸ hdist)
  apply Subtype.ext; exact hm.symm.trans (congrArg r he)

-- The punctured reciprocal sequence fails the paired-sequence test in its intrinsic metric.
example : DiscreteTopology (range r) ∧ ¬ Lebesgue (range r) := by
  refine ⟨reciprocal_discrete, fun h ↦ ?_⟩
  let a (n : ℕ) : range r := ⟨r n, mem_range_self n⟩
  have hn (n : ℕ) : a n ≠ a (n+1) := by
    intro he; have hv := congrArg Subtype.val he
    change 1 / ((n : ℝ) + 1) = 1 / ((n+1 : ℕ) + 1 : ℝ) at hv
    push_cast at hv; field_simp at hv; linarith
  have hd : Tendsto (fun n ↦ dist (a n) (a (n+1))) atTop (𝓝 0) := by
    change Tendsto (fun n ↦ dist (r n) (r (n+1))) atTop (𝓝 0)
    have hs : Tendsto (fun n : ℕ ↦ r (n+1)) atTop (𝓝 0) := rl.comp (tendsto_add_atTop_nat 1)
    simpa only [dist_self] using rl.dist hs
  obtain ⟨z, φ, hφ, hz, _⟩ := paired_sequences_iff.mp h a (fun n ↦ a (n+1)) hn hd
  have he : z.val = 0 := tendsto_nhds_unique (continuous_subtype_val.continuousAt.tendsto.comp hz)
    (rl.comp hφ.tendsto_atTop)
  obtain ⟨n, hn⟩ := z.prop; exact (pos n).ne' (hn.trans he)

-- Restoring the missing limit gives a compact space and hence a radius for every cover.
example : Lebesgue ↥(insert 0 (range r)) := by
  let := isCompact_iff_compactSpace.mp rl.isCompact_insert_range
  intro C ho hc
  obtain ⟨δ, hd, hh⟩ := lebesgue_number_lemma_of_metric_sUnion isCompact_univ ho hc
  exact ⟨δ, hd, fun x ↦ hh x trivial⟩

-- A literal noncompact subset of the real line, with a whole interval of nonisolated points.
private def tailSet : Set ℝ := Icc 0 1 ∪ range (fun n : ℕ ↦ (n : ℝ) + 3)

private def coreIncl : unitInterval → tailSet := fun x ↦ ⟨x.val, Or.inl x.prop⟩
private def tailIncl (n : ℕ) : tailSet := ⟨(n : ℝ) + 3, Or.inr ⟨n, rfl⟩⟩

example : Lebesgue tailSet ∧ ¬ CompactSpace tailSet ∧ ¬ DiscreteTopology tailSet := by
  have hc : Continuous coreIncl := by unfold coreIncl; fun_prop
  have ht (x : tailSet) : x ∈ range coreIncl ∨ ∃ n, x = tailIncl n := by
    rcases x.prop with hx | ⟨n, hn⟩
    · exact .inl ⟨⟨x.val, hx⟩, Subtype.ext rfl⟩
    · exact .inr ⟨n, Subtype.ext hn.symm⟩
  constructor
  · apply exists_kernel_iff.mpr
    refine ⟨range coreIncl, isCompact_range hc, fun ε hε ↦ ⟨1, one_pos, ?_⟩⟩
    intro x hx y hy
    rcases ht x with hk | ⟨n, rfl⟩
    · exact (hx (mem_thickening_iff.mpr ⟨x, hk, dist_self x ▸ hε⟩)).elim
    rcases ht y with ⟨t, rfl⟩ | ⟨m, rfl⟩
    · change 1 ≤ dist ((n : ℝ) + 3) (t : ℝ)
      rw [Real.dist_eq]; linarith [le_abs_self ((n : ℝ) + 3 - t), t.2.2]
    · change 1 ≤ dist ((n : ℝ) + 3) ((m : ℝ) + 3)
      simpa using Nat.pairwise_one_le_dist (show n ≠ m from fun he ↦ hy (congrArg tailIncl he.symm))
  constructor
  · intro h
    have hb := (isCompact_range (continuous_subtype_val (p := fun x ↦ x ∈ tailSet))).bddAbove
    obtain ⟨M, hM⟩ := hb; obtain ⟨n, hn⟩ := exists_nat_gt M
    have hbad := hM (mem_range_self (f := fun x : tailSet ↦ x.val) (tailIncl n))
    change (n : ℝ) + 3 ≤ M at hbad; linarith
  · intro h
    have hd := (isPreconnected_range hc).isDiscrete_iff_subsingleton.mp
      (isDiscrete_iff_discreteTopology.mpr inferInstance)
    have he := hd (mem_range_self (f := coreIncl) 0) (mem_range_self (f := coreIncl) 1)
    exact zero_ne_one (congrArg Subtype.val he : (0 : ℝ) = 1)

end

end AtsujiTest
