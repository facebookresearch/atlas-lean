/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Real.ChargedRightSteps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Analysis.Real

open MathlibExt.Analysis.Real Set Filter Topology

private noncomputable def jump (t : ℝ) : ℝ := if 1 < t then 3 else 0

-- A right jump consumes the entire charge at the departure point. At that point no
-- sufficiently small positive slope allowance alone could reach any later point.
example : dist (jump 0) (jump 2) ≤ 3 ∧ ∀ u ∈ Ioc (1 : ℝ) 2, u - 1 < dist (jump 1) (jump u) := by
  constructor
  · have hleft : ∀ t ∈ Ioc (0 : ℝ) 2, LowerSemicontinuousWithinAt
        (fun s => dist (jump 0) (jump s) - (0 : ℝ)) (Icc 0 t) t := by
      intro t _ b hb
      by_cases ht : 1 < t
      · have ev : ∀ᶠ s in 𝓝[Icc 0 t] t, 1 < s :=
          Filter.Eventually.filter_mono nhdsWithin_le_nhds (Ioi_mem_nhds ht)
        exact ev.mono fun s hs => by simpa [jump, ht, hs] using hb
      · have ev : ∀ᶠ s in 𝓝[Icc 0 t] t, s ∈ Icc 0 t := self_mem_nhdsWithin
        exact ev.mono fun s hs => by
          have hs' : ¬1 < s := fun h => ht (h.trans_le hs.2)
          simpa [jump, ht, hs'] using hb
    let fee (x : ℝ) : ℝ := if x = 1 then 3 else 0
    have total (s : Finset ℝ) (_ : (↑s : Set ℝ) ⊆ Ico 0 2) : ∑ x ∈ s, fee x ≤ 3 := by
      simp only [fee, Finset.sum_ite_eq']
      split <;> norm_num
    have h := dist_le_of_charged_right_steps (by norm_num : (0 : ℝ) ≤ 2) jump
      (fun _ => 0) fee hleft (by
        intro t ht ε hε
        rcases lt_trichotomy t 1 with h | rfl | h
        · refine ⟨1, ⟨h, by norm_num⟩, ?_⟩
          have hp := mul_pos hε (sub_pos.mpr h)
          norm_num [jump, fee, h.not_gt, h.ne]
          linarith
        · refine ⟨2, ⟨by norm_num, le_rfl⟩, ?_⟩
          norm_num [jump, fee, Real.dist_eq]
          linarith
        · refine ⟨2, ⟨ht.2, le_rfl⟩, ?_⟩
          have hp := mul_pos hε (sub_pos.mpr ht.2)
          norm_num [jump, fee, h, h.ne']
          linarith) total
    simpa using h
  · intro u hu
    norm_num [jump, hu.1, Real.dist_eq]
    linarith [hu.2]

-- The upper bound in the charged example is attained.
example : dist (jump 0) (jump 2) = 3 := by norm_num [Real.dist_eq, jump]

-- Without left lower semicontinuity at the endpoint, even zero-cost steps from
-- every earlier point can miss the entire endpoint displacement.
example : ∃ g : ℝ → ℝ, (∀ t ∈ Ico (0 : ℝ) 1, ∃ u ∈ Ioc t 1, dist (g t) (g u) = 0) ∧
    dist (g 0) (g 1) = 1 := by
  refine ⟨fun t => if t < 1 then 0 else 1, ?_, by norm_num [Real.dist_eq]⟩
  intro t ht
  obtain ⟨u, htu, hu⟩ := exists_between ht.2
  exact ⟨u, ⟨htu, hu.le⟩, by simp [ht.2, hu]⟩

end MathlibExtTest.Analysis.Real
