/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.RealNumbers.PeriodicRangeSampling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-! # Exact and approximate range capture for continuous periodic functions -/

open Set Function Real

namespace PeriodicRangeSamplingTest

-- Lebl I v6.3, §3.3, Ex. 3.3.8, p. 136. The extremal values are achieved inputs, not just bounds.
example {P : ℝ} (hP : 0 < P) {f : ℝ → ℝ} (hf : Continuous f) (hp : Periodic f P) :
    ∃ a b : ℝ, (∀ t, f a ≤ f t) ∧ ∀ t, f t ≤ f b := by
  have hK := hp.compact_of_continuous hP.ne' hf
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hK.exists_isLeast (range_nonempty f)
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := hK.exists_isGreatest (range_nonempty f)
  exact ⟨a, b, fun t ↦ ha (mem_range_self t), fun t ↦ hb (mem_range_self t)⟩

-- A translated half-open window already samples every value, including the seam residue.
example {f : ℝ → ℝ} (hf : Continuous f) (hp : Periodic f 2) : f '' Ico 3 5 = range f := by
  have : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  apply (periodic_image_eq_range_iff (P := 2) (by norm_num) _).2 _ f hf hp
  rw [show (5 : ℝ) = 3 + 2 by norm_num]
  exact AddCircle.coe_image_Ico_eq (2 : ℝ) 3

-- At exactly one period cosine misses its maximum on the open window, but approaches it there.
example : (1 : ℝ) ∉ cos '' Ioo 0 (2 * π) ∧ (1 : ℝ) ∈ closure (cos '' Ioo 0 (2 * π)) := by
  have hP : 0 < 2 * π := by positivity
  constructor
  · rintro ⟨x, hx, he⟩
    have hx₀ := (cos_eq_one_iff_of_lt_of_lt (by linarith [hx.1]) hx.2).mp he
    exact hx.1.ne' hx₀
  · have h := (periodic_sampling_window_iff hP 0 (2 * π)).2.2.mpr (by simp)
    rw [h cos continuous_cos cos_periodic]
    exact ⟨0, cos_zero⟩

-- At the same threshold the open window gives a dense but proper set of residues.
example : let q := fun x : ℝ ↦ (x : AddCircle (2 : ℝ))
          Dense (q '' Ioo 3 5) ∧ q '' Ioo 3 5 ≠ univ := by
  have hP : 0 < (2 : ℝ) := by norm_num
  have H := periodic_sampling_window_iff hP 3 5
  refine ⟨(periodic_image_closure_eq_range_iff hP _).mp (H.2.2.mpr (by norm_num)), ?_⟩
  intro hall
  have h := H.2.1.mp ((periodic_image_eq_range_iff hP _).mpr hall)
  norm_num at h

-- A short closed window fails the universal exact test, while a longer open one passes it.
example : (¬ ∀ f : ℝ → ℝ, Continuous f → Periodic f 2 → f '' Icc 3 4 = range f) ∧
    ∀ f : ℝ → ℝ, Continuous f → Periodic f 2 → f '' Ioo 3 6 = range f := by
  have hP : 0 < (2 : ℝ) := by norm_num
  refine ⟨fun h ↦ ?_, (periodic_sampling_window_iff hP 3 6).2.1.mpr (by norm_num)⟩
  have hlen := (periodic_sampling_window_iff hP 3 4).1.mp h
  norm_num at hlen

-- A singleton misses −1 even after taking the closure of its sampled cosine values.
example : ¬ Dense ((fun x : ℝ ↦ (x : AddCircle (2 * π))) '' ({0} : Set ℝ)) := by
  intro hd
  have h := (periodic_image_closure_eq_range_iff (by positivity : 0 < 2 * π) _).2 hd
    cos continuous_cos cos_periodic
  have hm : (-1 : ℝ) ∈ closure (cos '' ({0} : Set ℝ)) := h ▸ ⟨π, cos_pi⟩
  norm_num at hm

end PeriodicRangeSamplingTest
