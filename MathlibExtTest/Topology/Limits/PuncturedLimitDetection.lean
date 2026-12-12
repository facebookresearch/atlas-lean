/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Limits.PuncturedLimitDetection
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Algebra.Order.Archimedean

/-! # A one-sided failure, a dense restriction, and punctures with no nearby points -/

open Set Metric Filter Topology

namespace PuncturedLimitDetectionTest

local notation "S" => Icc (-1 : ℝ) 1
local notation "A" => Icc (0 : ℝ) 1

private theorem missed : (0 : ℝ) ∈ closure ((S \ {0}) \ closure A) := by
  have h : (0 : ℝ) ∈ closure (Ioo (-1 : ℝ) 0) := by rw [closure_Ioo (by norm_num)]; norm_num
  refine closure_mono ?_ h
  intro x hx
  rw [isClosed_Icc.closure_eq]
  exact ⟨⟨⟨hx.1.le, hx.2.le.trans zero_le_one⟩, hx.2.ne⟩, fun hh ↦ hx.2.not_ge hh.1⟩

-- Lebl I v6.3, Ex. 3.1.7, p. 120: on [0,1] the punctured limit is zero, whereas on [−1,1]
-- there is no limit at all. Both sides really do accumulate at the center.
example : ∃ f : ℝ → ℝ, Tendsto f (𝓝[A \ {0}] 0) (𝓝 0) ∧ ¬ ∃ L : ℝ,
    Tendsto f (𝓝[S \ {0}] 0) (𝓝 L) := by
  obtain ⟨f, u, _, _, hzero, hu, hseq⟩ := exists_unit_witness_of_not_locally_dense missed
  have hA : Tendsto f (𝓝[A \ {0}] 0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (a := 0) (s := A \ {0})] with x hx
    exact (hzero hx.1).symm
  refine ⟨f, hA, ?_⟩
  rintro ⟨L, hL⟩
  have hr : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo (by norm_num)]; norm_num
  have hsub : Ioo (0 : ℝ) 1 ⊆ A \ {0} := fun _ hx ↦ ⟨Ioo_subset_Icc_self hx, hx.1.ne'⟩
  have : (𝓝[A \ {0}] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (closure_mono hsub hr)
  have hL' := hL.mono_left (nhdsWithin_mono _ (show A \ {0} ⊆ S \ {0} from
    fun x hx ↦ ⟨⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hx.1.1, hx.1.2⟩, hx.2⟩))
  have he := tendsto_nhds_unique hL' hA
  have ht : Tendsto u atTop (𝓝[S \ {0}] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hu, Eventually.of_forall fun n ↦ (hseq n).1.1⟩
  have h1 : Tendsto (f ∘ u) atTop (𝓝 1) := tendsto_const_nhds.congr (fun n ↦ (hseq n).2.symm)
  exact zero_ne_one (he.symm.trans (tendsto_nhds_unique (hL.comp ht) h1))

-- The converse criterion rules out uniform detection on the half interval, even for maps
-- continuous away from zero: the negative side accumulates outside its closure.
example : ¬ ∀ (f : ℝ → ℝ) (L : ℝ), ContinuousOn f (S \ {0}) →
    Tendsto f (𝓝[A \ {0}] 0) (𝓝 L) → Tendsto f (𝓝[S \ {0}] 0) (𝓝 L) := by
  intro h
  have hAS : A ⊆ S := fun _ hx ↦ ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hx.1, hx.2⟩
  obtain ⟨V, hV, hlocal⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    ((continuous_punctured_limits_detected_iff hAS 0).mp h)
  obtain ⟨x, hx, hxS, hnot⟩ := mem_closure_iff_nhds.mp missed V hV
  exact hnot (hlocal ⟨hx, hxS⟩)

private abbrev rationals := range (Rat.cast : ℚ → ℝ)

-- Restricting to rational arguments detects limits for functions continuous away from zero.
example (f : ℝ → ℝ) (L : ℝ) (hf : ContinuousOn f (univ \ {0}))
    (ha : Tendsto f (𝓝[rationals \ {0}] 0) (𝓝 L)) : Tendsto f (𝓝[univ \ {0}] 0) (𝓝 L) := by
  have hd : Dense rationals := Rat.denseRange_cast
  exact (continuous_punctured_limits_detected_iff (subset_univ rationals) 0).2
    (by rw [hd.closure_eq]; exact univ_mem) f L hf ha

-- The same rational test does not detect limits of arbitrary functions.
example : ¬ ∀ (f : ℝ → ℝ) (L : ℝ), Tendsto f (𝓝[rationals \ {0}] 0) (𝓝 L) ↔
    Tendsto f (𝓝[univ \ {0}] 0) (𝓝 L) := by
  intro h
  have hmem := (all_punctured_limits_detected_iff (subset_univ rationals) 0).mp h
  have hi := mem_closure_iff_frequently.mp (dense_irrational 0)
  obtain ⟨x, hx, hall⟩ := (hi.and_eventually (mem_nhdsWithin_iff_eventually.mp hmem)).exists
  have h0 : x ≠ 0 := fun he ↦ hx ⟨0, by simp [he]⟩
  exact hx (hall ⟨mem_univ x, h0⟩)

-- Removing only the center never changes a punctured limit, even without continuity.
example (T : Set ℝ) (c L : ℝ) (f : ℝ → ℝ) :
    Tendsto f (𝓝[(T \ {c}) \ {c}] c) (𝓝 L) ↔ Tendsto f (𝓝[T \ {c}] c) (𝓝 L) :=
  (all_punctured_limits_detected_iff (sdiff_subset : T \ {c} ⊆ T) c).mpr self_mem_nhdsWithin f L

-- With the center isolated, even the empty restriction detects every (vacuous) limit.
example (c : ℝ) : ∀ (f : ℝ → ℝ) (L : ℝ), ContinuousOn f ({c} \ {c}) →
    Tendsto f (𝓝[(∅ : Set ℝ) \ {c}] c) (𝓝 L) → Tendsto f (𝓝[{c} \ {c}] c) (𝓝 L) := by
  apply (continuous_punctured_limits_detected_iff (empty_subset {c}) c).mpr
  simp

end PuncturedLimitDetectionTest
