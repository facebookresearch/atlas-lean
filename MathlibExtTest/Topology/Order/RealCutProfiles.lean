/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Order.RealCutProfiles
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Instances.Rat

/-! # Complementary rational cuts and profiles not attained by any real input -/

open Set Filter Topology Real

namespace RealCutProfilesTest

private abbrev Q := range (Rat.cast : ℚ → ℝ)
private abbrev T := {t : ℝ | Irrational t}

-- Lebl I v6.3, §7.2, Exercise 7.2.5, p. 272: two opens containing the specified points
-- in the prescribed order. They are disjoint and cover all of ℚ, not just those two points.
example (a b : ℚ) (hne : a ≠ b) : ∃ U V : Set ℚ, IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ b ∈ V ∧
    Disjoint U V ∧ U ∪ V = univ := by
  have sep (x y : ℚ) (hlt : x < y) : ∃ W : Set ℚ, IsClopen W ∧ x ∈ W ∧ y ∉ W := by
    obtain ⟨d, hd, hxd, hdy⟩ := dense_irrational.exists_between (Rat.cast_lt.mpr hlt)
    let W := (Rat.cast : ℚ → ℝ) ⁻¹' Iio d
    have he : W = (Rat.cast : ℚ → ℝ) ⁻¹' Iic d := by
      ext q
      exact ⟨fun h ↦ (show (q : ℝ) < d from h).le, fun h ↦ lt_of_le_of_ne h
        (fun he ↦ hd ⟨q, he⟩)⟩
    exact ⟨W, ⟨he ▸ isClosed_Iic.preimage Rat.isEmbedding_coe_real.continuous,
      isOpen_Iio.preimage Rat.isEmbedding_coe_real.continuous⟩, hxd, hdy.not_gt⟩
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨W, hc, ha, hb⟩ := sep a b h
    exact ⟨W, Wᶜ, hc.isOpen, hc.isClosed.isOpen_compl, ha, hb,
      disjoint_compl_right, union_compl_self W⟩
  · obtain ⟨W, hc, hb, ha⟩ := sep b a h
    exact ⟨Wᶜ, W, hc.isClosed.isOpen_compl, hc.isOpen, ha, hb,
      disjoint_compl_left, compl_union_self W⟩

example : IsEmbedding (fun (x : Q) (t : T) ↦ decide (t.val < x.val)) :=
  (isEmbedding_cut_profile_iff Rat.denseRange_cast).mpr
    ⟨dense_irrational, Set.disjoint_left.mpr fun _ hq ht ↦ ht hq⟩

-- Adding even a single rational threshold to the dense irrational thresholds breaks continuity
-- at that particular input, despite density of the enlarged dictionary.
example : ¬ ContinuousAt (fun (x : Q) (t : ↥(insert (0 : ℝ) T)) ↦ decide (t.val < x.val))
    (⟨0, ⟨0, by simp⟩⟩ : Q) := by
  intro h
  exact ((continuousAt_cut_profile_iff Rat.denseRange_cast _).mp h) (mem_insert ..)

-- With no thresholds every profile is continuous, but the map is not an embedding.
example : Continuous (fun (x : Q) (t : (∅ : Set ℝ)) ↦ decide (t.val < x.val)) ∧
    ¬ IsEmbedding (fun (x : Q) (t : (∅ : Set ℝ)) ↦ decide (t.val < x.val)) := by
  refine ⟨continuous_iff_continuousAt.mpr (fun x ↦ (continuousAt_cut_profile_iff
    Rat.denseRange_cast x).mpr (notMem_empty _)), fun h ↦ ?_⟩
  have hd := ((isEmbedding_cut_profile_iff Rat.denseRange_cast).mp h).1
  simpa using hd (0 : ℝ)

-- The weak cut at zero is an antitone limit profile on all real thresholds, but is never a
-- strict cut profile on those thresholds, even if all real inputs are allowed.
example : let f := fun (x t : (univ : Set ℝ)) ↦ decide (t.val < x.val)
          let p := fun t : (univ : Set ℝ) ↦ decide (t.val ≤ 0)
          p ∈ closure (range f) ∧ p ∉ range f := by
  let p (t : (univ : Set ℝ)) := decide (t.val ≤ 0)
  refine ⟨?_, ?_⟩
  · rw [closure_range_cut_profile dense_univ]
    exact fun a b hab ↦ Bool.le_iff_imp.mpr fun hb ↦ decide_eq_true
      ((show a.val ≤ b.val from hab).trans (of_decide_eq_true hb))
  · rintro ⟨x, hx⟩
    have h0 := congrFun hx (⟨0, mem_univ _⟩ : (univ : Set ℝ))
    have hp : 0 < x.val := by simpa using h0
    have hhalf := congrFun hx (⟨x.val / 2, mem_univ _⟩ : (univ : Set ℝ))
    simp [half_lt_self hp, not_le.mpr (half_pos hp)] at hhalf

-- A profile which is false at zero and true at one cannot be approximated, even though
-- each of these two coordinate values occurs on its own.
example : let p := fun t : (univ : Set ℝ) ↦ decide (0 < t.val)
          p ∉ closure (range (fun (x : Q) (t : (univ : Set ℝ)) ↦ decide (t.val < x.val))) := by
  dsimp only
  rw [closure_range_cut_profile Rat.denseRange_cast]
  intro hp
  have h01 : (⟨0, mem_univ _⟩ : (univ : Set ℝ)) ≤ ⟨1, mem_univ _⟩ := zero_le_one (α := ℝ)
  have h := Bool.le_iff_imp.mp (hp h01) (by norm_num)
  norm_num at h

end RealCutProfilesTest
