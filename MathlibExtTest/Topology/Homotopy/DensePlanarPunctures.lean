/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.DensePlanarPunctures
import Mathlib.Tactic

/-! Distinct tangent circles may have the same winding at one puncture but not another. -/

noncomputable section
open PlanarPunctures Metric Set
namespace DensePlanarPuncturesTest

private def holes : Set ℂ := {(-1 : ℂ), -3}
private def b : (holesᶜ : Set ℂ) := ⟨0, by norm_num [holes]⟩
private def near : holes := ⟨-1, by simp [holes]⟩
private def far : holes := ⟨-3, by simp [holes]⟩
private lemma real_dist (a c : ℝ) : dist (a : ℂ) c = |a - c| := by
  rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
private def radius {r : ℝ} (hr : 0 < r) (h₁ : |(-1 : ℝ) + r| ≠ r)
    (h₃ : |(-3 : ℝ) + r| ≠ r) : admissible holes b.val := by
  refine ⟨r, hr, Set.disjoint_left.mpr ?_⟩
  intro z hz H; rcases H with (rfl | H); swap; have := Set.mem_singleton_iff.mp H; subst z
  all_goals
    rw [mem_sphere] at hz
    change dist _ (0 - (r : ℂ)) = r at hz
    rw [zero_sub, ← Complex.ofReal_neg] at hz
  · apply h₃; rw [show (-3 : ℂ) = ((-3 : ℝ) : ℂ) by norm_num] at hz
    rwa [real_dist, sub_neg_eq_add] at hz
  · apply h₁; rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num] at hz
    rwa [real_dist, sub_neg_eq_add] at hz
private def r₁ := radius (r := 1) (by norm_num) (by norm_num) (by norm_num)
private def r₂ := radius (r := 2) (by norm_num) (by norm_num) (by norm_num)

-- Both go around -1, only the larger goes around -3. No density assumed for evaluation.
example : (windingAt b near (loopClass b r₁)).toAdd = 1 ∧
    (windingAt b near (loopClass b r₂)).toAdd = 1 ∧
    (windingAt b far (loopClass b r₁)).toAdd = 0 ∧
    (windingAt b far (loopClass b r₂)).toAdd = 1 := by
  simp only [read_circle, mem_ball]
  change (if dist (-1 : ℂ) (0 - (1 : ℂ)) < 1 then (1 : ℤ) else 0) = 1 ∧
    (if dist (-1 : ℂ) (0 - (2 : ℂ)) < 2 then (1 : ℤ) else 0) = 1 ∧
    (if dist (-3 : ℂ) (0 - (1 : ℂ)) < 1 then (1 : ℤ) else 0) = 0 ∧
    (if dist (-3 : ℂ) (0 - (2 : ℂ)) < 2 then (1 : ℤ) else 0) = 1
  norm_num [dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_neg,
    ← Complex.ofReal_sub, Complex.norm_real]

end DensePlanarPuncturesTest
