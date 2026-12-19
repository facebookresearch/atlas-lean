/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Variational.VanishingWeightSelection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Set Filter Topology

namespace MathlibExtTest.Analysis.Variational

open MathlibExt.Analysis.Variational

-- The primary minimizers form the nonnegative ray; the secondary cost is unbounded below
-- on the whole space, but selects zero on the ray.
private noncomputable def loss (x : ℝ) := max 0 (-x)

private theorem zero_min : IsMinOn loss univ 0 := by
  refine isMinOn_iff.mpr fun x _ => ?_
  simp [loss]

example {u w e : ℕ → ℝ} {K : Set ℝ} (hK : IsCompact K) (hu : ∀ᶠ n in atTop, u n ∈ K)
    (hw : ∀ᶠ n in atTop, 0 < w n) (hw0 : Tendsto w atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 0))
    (hcmp : ∀ y, ∀ᶠ n in atTop, loss (u n) + w n * u n ≤ loss y + w n * (y + e n)) :
    Tendsto u atTop (𝓝 0) := by
  have hc : Continuous loss := continuous_const.max continuous_id.neg
  refine tendsto_of_unique_lexicographic_min hK hu hc.lowerSemicontinuous
    continuous_id.lowerSemicontinuous hw hw0 he hcmp ?_
  intro x _ hx hsel
  have h₁ := isMinOn_iff.mp hx 0 (mem_univ _)
  have h₂ : x ≤ 0 := isMinOn_iff.mp hsel 0 zero_min
  simp only [loss, neg_zero, max_self] at h₁
  linarith [le_max_right (0 : ℝ) (-x)]

-- An absolute error equal to the weight can keep the wrong primary minimizer at one.
example (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    (∀ y, loss 1 + t * 1 ≤ loss y + t * (y + 1)) ∧
      ¬ IsMinOn (id : ℝ → ℝ) {x | IsMinOn loss univ x} 1 := by
  constructor
  · intro y
    have hy := le_max_right (0 : ℝ) (-y)
    have h0 := le_max_left (0 : ℝ) (-y)
    have h := mul_le_mul_of_nonneg_left hy ht.le
    have hh := mul_le_mul_of_nonneg_right ht1 h0
    norm_num [loss]
    linarith
  · intro h
    have hbad : (1 : ℝ) ≤ 0 := isMinOn_iff.mp h 0 zero_min
    exact one_pos.not_ge hbad

end MathlibExtTest.Analysis.Variational
