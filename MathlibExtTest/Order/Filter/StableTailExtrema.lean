/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.Filter.StableTailExtrema
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

/-! # Finite unattained bounds and positive/negative infinite tails -/

open Set Filter Topology

namespace StableTailExtremaTest

private noncomputable def u (n : ℕ) : ℝ := -(1 / (n + 1 : ℝ))
private lemma neg_u (n : ℕ) : u n < 0 := by unfold u; apply neg_lt_zero.mpr; positivity

-- The tail from index 3 has supremum zero but no zero term.
example : (∀ j ≥ (3 : ℕ), sSup (u '' Ici j) = 0) ∧ limsup u atTop = 0 := by
  have hu : Tendsto u atTop (𝓝 0) := by
    unfold u
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have hlub : IsLUB (u '' Ici 3) 0 := by
    refine ⟨?_, fun b hb ↦ le_of_tendsto hu ?_⟩
    · rintro _ ⟨n, _, rfl⟩; exact (neg_u n).le
    · exact (eventually_ge_atTop 3).mono fun k hk ↦ hb ⟨k, hk, rfl⟩
  have he := hlub.csSup_eq ⟨u 3, 3, by simp, rfl⟩
  have lo : BddBelow (range u) := by
    refine ⟨-1, ?_⟩
    rintro _ ⟨k, rfl⟩
    simp only [u, neg_le_neg_iff]
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hi : BddAbove (range u) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (neg_u k).le⟩
  have hm : sSup (u '' Ici 3) ∉ u '' Ici 3 := by
    rw [he]; rintro ⟨n, _, hn⟩; exact (neg_u n).ne hn
  simpa only [he] using tail_sSup_and_limsup_eq_of_notMem u lo hi 3 hm

-- A single exceptional maximum does disappear on deleting the first term.
example : sSup ((fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0) '' Ici 1) = 0 := by
  have h : ((fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0) '' Ici 1) = {0} := by
    ext y
    constructor
    · rintro ⟨n, hn, rfl⟩
      have hn' : n ≠ 0 := Nat.ne_zero_of_lt hn
      simp [hn']
    · simp only [mem_singleton_iff]; rintro rfl; exact ⟨1, by simp, by simp⟩
  rw [h, csSup_singleton]

-- One late infinite tail forces both the first tail and the limit superior to be infinite.
example : sSup ((fun n : ℕ ↦ ((n : ℝ) : EReal)) '' Ici 0) = ⊤ ∧
    limsup (fun n : ℕ ↦ ((n : ℝ) : EReal)) atTop = ⊤ := by
  let v (n : ℕ) := ((n : ℝ) : EReal)
  have ht : Tendsto v atTop (𝓝 ⊤) := EReal.tendsto_coe_nhds_top_iff.mpr tendsto_natCast_atTop_atTop
  have he : sSup (v '' Ici 7) = ⊤ := top_unique (le_of_tendsto ht
    ((eventually_ge_atTop 7).mono fun k hk ↦ le_sSup ⟨k, hk, rfl⟩))
  obtain ⟨hs, hL⟩ := real_tail_sSup_and_limsup_eq_top (fun n : ℕ ↦ (n : ℝ)) 7 he
  exact ⟨hs 0, hL⟩

example : sInf ((fun n : ℕ ↦ ((-(n : ℝ)) : EReal)) '' Ici 9) = ⊥ ∧
    liminf (fun n : ℕ ↦ ((-(n : ℝ)) : EReal)) atTop = ⊥ := by
  let v (n : ℕ) := ((-(n : ℝ)) : EReal)
  have ht : Tendsto v atTop (𝓝 ⊥) := EReal.tendsto_coe_nhds_bot_iff.mpr
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have he : sInf (v '' Ici 2) = ⊥ := bot_unique (ge_of_tendsto ht
    ((eventually_ge_atTop 2).mono fun k hk ↦ sInf_le ⟨k, hk, rfl⟩))
  obtain ⟨hs, hL⟩ := real_tail_sInf_and_liminf_eq_bot (fun n : ℕ ↦ -(n : ℝ)) 2 he
  exact ⟨hs 9, hL⟩

end StableTailExtremaTest
