/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Variational.CommonTilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Analysis.Variational

open MathlibExt.Analysis.Variational
open scoped NNReal

-- With a constant first objective, a tilt can spend at most one unit of slack,
-- and at most the distance. Both regimes occur on the real line.
example (δ : ℝ) :
    (∀ p : ℝ → ℝ, LipschitzWith 1 p → ∀ x, (∀ z, 0 + p x ≤ 0 + p z + 1) →
      ∀ y, min 2 |x| + p x ≤ min 2 |y| + p y + δ) ↔ 3 ≤ δ := by
  rw [near_min_transfer_iff (fun _ => 0) (fun x : ℝ => min 2 |x|) 1 1 δ]
  have hzero (y : ℝ) : sInf (Set.range fun z : ℝ => 0 + (1 : ℝ≥0) * dist z y) = 0 := by
    have hb : 0 ∈ lowerBounds (Set.range fun z : ℝ => 0 + (1 : ℝ≥0) * dist z y) := by
      rintro _ ⟨z, rfl⟩
      simp
    exact le_antisymm (csInf_le ⟨0, hb⟩ ⟨y, by simp⟩) (le_csInf (Set.range_nonempty _) hb)
  constructor
  · intro h
    have h20 := h 2 (fun z => by simp; linarith [dist_nonneg (x := (2 : ℝ)) (y := z)]) 0
    rw [hzero] at h20
    norm_num [Real.dist_eq] at h20
    linarith
  · intro h x _ y
    rw [hzero]
    have hy := le_min (show (0 : ℝ) ≤ 2 by norm_num) (abs_nonneg y)
    linarith [min_le_left (2 : ℝ) |x|, le_max_right (-(↑(1 : ℝ≥0) * dist x y)) (0 - 1 - 0 : ℝ)]

-- For the unbounded-below objective f(t) = t, the least normalized tilt at
-- zero with zero tolerance is -t. Neither f nor the tilt has a lower bound.
example : IsLeast {p : ℝ → ℝ | LipschitzWith 1 p ∧ p 0 = 0 ∧ ∀ z, 0 ≤ z + p z + 0}
    (fun t => -t) := by
  have hdist (x y : ℝ) : x ≤ y + (1 : ℝ≥0) * dist x y := by
    rw [Real.dist_eq, NNReal.coe_one, one_mul]
    linarith [le_abs_self (x - y)]
  have h := isLeast_normalized_tilt (fun z : ℝ => z) 1 0 0
    (fun z => by simpa only [add_zero] using hdist 0 z)
  have he (y : ℝ) : sInf (Set.range fun z : ℝ => z + (1 : ℝ≥0) * dist z y) = y := by
    have hb : y ∈ lowerBounds (Set.range fun z : ℝ => z + (1 : ℝ≥0) * dist z y) := by
      rintro _ ⟨z, rfl⟩
      change y ≤ z + (1 : ℝ≥0) * dist z y
      rw [dist_comm]
      exact hdist y z
    exact le_antisymm (csInf_le ⟨_, hb⟩ ⟨y, by simp⟩) (le_csInf (Set.range_nonempty _) hb)
  have hcone (y : ℝ) : -((1 : ℝ≥0) * dist 0 y) ≤ -y := by
    have hy := hdist y 0
    rw [dist_comm] at hy
    linarith
  simpa only [he, sub_zero, zero_sub, max_eq_right (hcone _)] using h

-- Even for an unbounded-below Lipschitz objective, exact transfer forces the
-- second objective to differ by a constant. The negative tilt makes every point tie.
example {X : Type*} [PseudoMetricSpace X] (f g : X → ℝ) (K : ℝ≥0) (hf : LipschitzWith K f) :
    (∀ p : X → ℝ, LipschitzWith K p → ∀ x, (∀ z, f x + p x ≤ f z + p z + 0) →
      ∀ y, g x + p x ≤ g y + p y + 0) ↔ ∀ x y, g x - f x = g y - f y := by
  constructor
  · intro h
    have hn : LipschitzWith K (fun z => -f z) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_comm x y, Real.dist_eq, neg_sub_neg]
      exact (Real.dist_eq (f y) (f x)).symm.trans_le (hf.dist_le_mul y x)
    have aux (x y : X) := h _ hn x (fun z => by simp) y
    intro x y
    linarith [aux x y, aux y x]
  · intro h p _ x hx y
    linarith only [h x y, hx y]

end MathlibExtTest.Analysis.Variational
