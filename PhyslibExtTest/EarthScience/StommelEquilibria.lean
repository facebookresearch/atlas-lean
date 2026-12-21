/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.StommelEquilibria
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open EarthScience EarthScience.Stommel

namespace PhyslibExtTest.EarthScience

-- At l = 3, the two boundary values of the three-root interval are 1 and 4/3.
example (m : ℝ) (hm : 0 ≤ m) :
    (∃ x y z : ℝ, 0 ≤ x ∧ x < y ∧ y < z ∧ drift 3 m x = 0 ∧ drift 3 m y = 0 ∧
      drift 3 m z = 0) ↔ 1 < m ∧ m < 4 / 3 := by
  rw [stommel_three_equilibria_iff (by norm_num) hm]
  norm_num [foldForcing]

-- At the corner the larger thermal root and the haline root coincide.
example (y : ℝ) : drift 3 1 y = 0 ↔ y = 1 / 3 ∨ y = 1 := by
  rw [stommel_equilibria_iff (by norm_num) (by norm_num)]
  have a : Real.sqrt 4 = 2 := by
    exact (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).2 (by norm_num)
  have b : Real.sqrt 16 = 4 := by
    exact (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num [foldForcing, lowerRoot, upperRoot, halineRoot, a, b]

-- At the upper fold the two thermal roots merge, but the haline root does not.
example : lowerRoot 3 (foldForcing 3) = upperRoot 3 (foldForcing 3) ∧
    1 < halineRoot 3 (foldForcing 3) ∧
    deriv (deriv (drift 3 (foldForcing 3))) (turningPoint 3) = 6 := by
  obtain ⟨_, _, _, a, b, _, _, d, e⟩ := stommel_fold_derivatives (by norm_num : (1 : ℝ) < 3)
  exact ⟨a.trans b.symm, e, d.deriv.trans (by norm_num)⟩

-- The algebraic vertex need not lie on the thermal side. For l = 1/2,
-- forcing just above one gives no physical thermal root despite positive discriminant.
example (y : ℝ) : drift (1 / 2) (11 / 10) y = 0 ↔ y = halineRoot (1 / 2) (11 / 10) := by
  rw [stommel_equilibria_iff (by norm_num) (by norm_num)]
  norm_num [foldForcing]

example (m : ℝ) (lo : 1 < m) (hi : m < foldForcing 3) :
    deriv (drift 3 m) (lowerRoot 3 m) < 0 ∧ 0 < deriv (drift 3 m) (upperRoot 3 m) ∧
    deriv (drift 3 m) (halineRoot 3 m) < 0 := by
  obtain ⟨_, _, _, _, _, a, b, c⟩ := stommel_branch_derivatives (by norm_num) lo hi
  rw [a.deriv, b.deriv, c.deriv]
  rw [foldForcing, lt_div_iff₀ (by norm_num)] at hi
  have h : 0 < (1 + (3 : ℝ)) ^ 2 - 4 * 3 * m := by linarith
  have hm : 0 < m := by linarith
  exact ⟨neg_neg_of_pos (Real.sqrt_pos.2 h), Real.sqrt_pos.2 h,
    neg_neg_of_pos (Real.sqrt_pos.2 (by positivity))⟩

end PhyslibExtTest.EarthScience
