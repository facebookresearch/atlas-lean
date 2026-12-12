/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Sequences.FiniteExtremalLimits
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-! # One-sided infinite limits and a bounded sequence with a finite exceptional prefix -/

open Set Filter Topology

namespace FiniteExtremalLimitsTest

private def up (n : ℕ) := (n : ℝ)
private def down (n : ℕ) := -(n : ℝ)

private lemma up_top : Tendsto (fun n ↦ (up n : EReal)) atTop (𝓝 ⊤) :=
  EReal.tendsto_coe_nhds_top_iff.mpr tendsto_natCast_atTop_atTop
private lemma down_bot : Tendsto (fun n ↦ (down n : EReal)) atTop (𝓝 ⊥) :=
  EReal.tendsto_coe_nhds_bot_iff.mpr (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)

-- An infinite upper limit excludes an upper bound; an infinite lower limit excludes a lower bound.
example : ¬ BddAbove (range up) := by
  intro hb
  have hh := (Real.bddAbove_range_iff_limsup_coe_lt_top up).mp hb
  rw [up_top.limsup_eq] at hh
  exact hh.false

example : ¬ BddBelow (range down) := by
  intro hb
  have hh := (Real.bddBelow_range_iff_bot_lt_liminf_coe down).mp hb
  rw [down_bot.liminf_eq] at hh
  exact hh.false

-- The opposite direction deliberately allows +∞ as liminf and -∞ as limsup.
example : BddBelow (range up) := by
  apply (Real.bddBelow_range_iff_bot_lt_liminf_coe up).mpr
  rw [up_top.liminf_eq]
  exact bot_lt_top

example : BddAbove (range down) := by
  apply (Real.bddAbove_range_iff_limsup_coe_lt_top down).mpr
  rw [down_bot.limsup_eq]
  exact bot_lt_top

private def alt (n : ℕ) : ℝ := if Even n then 0 else 1

example : ∃ a b : ℝ, liminf (fun n ↦ (alt n : EReal)) atTop = a ∧
    limsup (fun n ↦ (alt n : EReal)) atTop = b := by
  apply (Real.bounded_range_iff_exists_finite_extremal_limits alt).mp
  constructor
  · refine ⟨0, ?_⟩; rintro _ ⟨n, rfl⟩; unfold alt; split <;> norm_num
  · refine ⟨1, ?_⟩; rintro _ ⟨n, rfl⟩; unfold alt; split <;> norm_num

private def spike (n : ℕ) : ℝ := if n = 0 then 100 else 0

-- Both extrema are zero, although the first term is 100: the conclusion bounds the entire range.
example : BddBelow (range spike) ∧ BddAbove (range spike) := by
  have ht : Tendsto (fun n ↦ (spike n : EReal)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    simp [spike, hn]
  apply (Real.bounded_range_iff_exists_finite_extremal_limits spike).mpr
  exact ⟨0, 0, ht.liminf_eq, ht.limsup_eq⟩

end FiniteExtremalLimitsTest
