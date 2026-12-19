/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.LoopTailOrientation

open LoopTailOrientation Set MeasureTheory
open scoped ContDiff

-- The repeated point is the joint, not a traversed edge. Both paths meet it at 0 and 1.
example (r : Bool) : walk r 0 = 0 ∧ walk r 1 = 0 ∧ walk r 2 = (-1, 0) := by
  cases r <;> norm_num [walk, Prod.zero_eq_mk]

-- On the closed piece ending at the corner, including the corner itself, the extension is regular.
example (r : Bool) : ∃ g : ℝ → ℝ × ℝ, ContDiff ℝ ∞ g ∧ EqOn (walk r) g (Icc 0 1) ∧
    deriv g 1 ≠ 0 := by
  obtain ⟨g, hg, he, hd⟩ := (trace_and_regularity.2 r).2.2.2.2 (Icc 0 1) (by simp)
  exact ⟨g, hg, he, hd 1 ⟨zero_le_one, le_rfl⟩⟩

-- With dx alone both values are −1, since the two endpoints are fixed.
example (r : Bool) : (∫ t in (0 : ℝ)..2, (deriv (walk r) t).1) = -1 := by
  simpa using integral_walk r 1 0

-- With 60x dy alone the loop reverses sign and the straight tail contributes nothing.
example (r : Bool) : (∫ t in (0 : ℝ)..2, (60 * (walk r t).1) * (deriv (walk r) t).2) =
    if r then -1 else 1 := by
  simpa [smul_eq_mul] using integral_walk r 0 1

-- Lebl II, Exercise 9.2.14: the allowed exceptional set is the singleton {0}; the proposed
-- two-sign conclusion fails for a smooth form with actual Mathlib curve integrals 0 and 2.
example : ∃ γ : Bool → Path (0 : ℝ × ℝ) (-1, 0),
    (∀ r t, γ r t = walk r (2 * (t : ℝ))) ∧ range (γ false) = range (γ true) ∧
    (∀ r, InjOn (γ r) ({0}ᶜ)) ∧ ∃ η : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ, ContDiff ℝ ∞ η ∧
      ¬ (curveIntegral η (γ false) = curveIntegral η (γ true) ∨
         curveIntegral η (γ false) = -curveIntegral η (γ true)) := by
  obtain ⟨γ, he, hr, hi, hw⟩ := arbitrary_curve_integrals
  obtain ⟨η, hs, h₀, h₂⟩ := hw 0 2
  refine ⟨γ, he, hr, fun r => (hi r).mono ?_, η, hs, ?_⟩
  · intro t ht
    change t ≠ 0 at ht
    change (0 : Set.Icc (0 : ℝ) 1) < t
    exact lt_of_le_of_ne bot_le ht.symm
  · rw [h₀, h₂]; norm_num
