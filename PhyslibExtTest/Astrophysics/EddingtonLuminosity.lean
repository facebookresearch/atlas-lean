/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PhyslibExt.Astrophysics.EddingtonLuminosity

open Real

namespace PhyslibExtTest.Astrophysics

-- At radius 1, set G, c, density, mass and opacity to 1. With luminosity q · 4π,
-- the total pressure has slope -1 and the radiation pressure has slope -q.
private theorem unitRadiusCriterion (q : ℝ) :
    (deriv (fun s : ℝ => (q - 1) * s) 1 < 0 ↔ q * (4 * π) < 4 * π) ∧
    (deriv (fun s : ℝ => (q - 1) * s) 1 = 0 ↔ q * (4 * π) = 4 * π) ∧
    (0 < deriv (fun s : ℝ => (q - 1) * s) 1 ↔ 4 * π < q * (4 * π)) := by
  have hgas (r : ℝ) : DifferentiableAt ℝ (fun s : ℝ => (q - 1) * s) r :=
    differentiableAt_id.const_mul _
  have hrad (r : ℝ) : DifferentiableAt ℝ (fun s : ℝ => -q * s) r :=
    differentiableAt_id.const_mul _
  have h := WantedExt.Physics.eddington_luminosity (G := 1) (c := 1)
    zero_lt_one zero_lt_one (fun s => (q - 1) * s) (fun s => -q * s)
    (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => q * (4 * π)) ({1} : Set ℝ)
    (by
      intro r hr
      obtain rfl : r = 1 := Set.mem_singleton_iff.mp hr
      exact ⟨zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, hgas 1, hrad 1⟩)
    (by
      intro r hr
      obtain rfl : r = 1 := Set.mem_singleton_iff.mp hr
      rw [deriv_fun_add (hgas 1) (hrad 1), deriv_const_mul_id, deriv_const_mul_id]
      norm_num
      ring)
    (by
      intro r hr
      obtain rfl : r = 1 := Set.mem_singleton_iff.mp hr
      rw [deriv_const_mul_id]
      simp only [mul_one, one_pow, neg_mul, one_mul, neg_div]
      rw [mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num) pi_ne_zero)])
  simpa only [mul_one, div_one] using h.1 1 (Set.mem_singleton 1)

example : deriv (fun s : ℝ => (1 / 2 - 1) * s) 1 < 0 :=
  (unitRadiusCriterion (1 / 2)).1.mpr (by linarith only [pi_pos])

example : deriv (fun s : ℝ => (1 - 1) * s) 1 = 0 :=
  (unitRadiusCriterion 1).2.1.mpr (one_mul _)

example : 0 < deriv (fun s : ℝ => (2 - 1) * s) 1 :=
  (unitRadiusCriterion 2).2.2.mpr (by linarith only [pi_pos])

end PhyslibExtTest.Astrophysics
