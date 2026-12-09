/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Elasticity.GriffithEnergyBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the Griffith energy balance

Positive and negative nonzero stresses give a concave energy with a unique maximum.
Concrete crack lengths and tensile stresses below, at, and above the fracture threshold
exercise the extension and release-rate criteria, together with the energy derivative.

Source: D. Roylance, [*Introduction to Fracture Mechanics*][roylance], course module, Department of
Materials Science and Engineering, MIT (2001), "The energy-balance approach" (pp. 2–5) and "The
stress intensity approach".

[roylance]: http://web.mit.edu/course/3/3.11/www/modules/frac.pdf
-/

open Real Set

namespace MathlibExtTest.Physics.GriffithEnergyBalance

example : ConcaveOn ℝ univ (fun a : ℝ => π * a - π * a ^ 2 / 2) := by
  have h := (MathlibExt.Physics.griffith_energy_balance (E := 1) (γ := π / 2)
    (by norm_num) (div_pos pi_pos (by norm_num))).1 1 (by norm_num)
  simpa [← mul_div_assoc, sub_eq_add_neg, neg_div] using h.1

example : ConcaveOn ℝ univ (fun a : ℝ => π * a - π * a ^ 2 / 2) := by
  have h := (MathlibExt.Physics.griffith_energy_balance (E := 1) (γ := π / 2)
    (by norm_num) (div_pos pi_pos (by norm_num))).1 (-1) (by norm_num)
  simpa [← mul_div_assoc, sub_eq_add_neg, neg_div] using h.1

example (a : ℝ) :
    π * a - π * a ^ 2 / 2 ≤ π - π / 2 ∧
      (π * a - π * a ^ 2 / 2 = π - π / 2 ↔ a = 1) := by
  have h := ((MathlibExt.Physics.griffith_energy_balance (E := 1) (γ := π / 2)
    (by norm_num) (div_pos pi_pos (by norm_num))).1 (-1) (by norm_num)).2.1 a
  simpa [← mul_div_assoc, pi_ne_zero, sub_eq_add_neg, neg_div] using h

example :
    π * (1 / 2 : ℝ) - π * (1 / 2 : ℝ) ^ 2 / 2 < π - π / 2 ∧
      π * 2 - π * (2 : ℝ) ^ 2 / 2 < π - π / 2 := by
  have h := (MathlibExt.Physics.griffith_energy_balance (E := 1) (γ := π / 2)
    (by norm_num) (div_pos pi_pos (by norm_num))).1 1 (by norm_num)
  have hm := h.2.2.1
  have hn := h.2.2.2
  norm_num [← mul_div_assoc, pi_ne_zero] at hm hn
  constructor
  · simpa [← mul_div_assoc, sub_eq_add_neg, neg_div] using hm (by norm_num : (1 / 2 : ℝ) ∈ Iic 1)
      (by norm_num : (1 : ℝ) ∈ Iic 1) (by norm_num : (1 / 2 : ℝ) < 1)
  · simpa [← mul_div_assoc, sub_eq_add_neg, neg_div] using hn (by norm_num : (1 : ℝ) ∈ Ici 1)
      (by norm_num : (2 : ℝ) ∈ Ici 1) (by norm_num : (1 : ℝ) < 2)

example :
    ¬ (∀ a' : ℝ, (1 / 2 : ℝ) < a' → π * a' - π * a' ^ 2 / 2 <
      π * (1 / 2 : ℝ) - π * (1 / 2 : ℝ) ^ 2 / 2) := by
  have h := (MathlibExt.Physics.griffith_energy_balance (E := 1) (γ := π / 2)
    (by norm_num) (div_pos pi_pos (by norm_num))).2 (1 / 2) 1 (by norm_num) (by norm_num)
  have hs : ¬ √(2 * 1 * (π / 2) / (π * (1 / 2 : ℝ))) ≤ (1 : ℝ) := by
    rw [sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1)]
    rw [div_le_iff₀ (mul_pos pi_pos (by norm_num : (0 : ℝ) < 1 / 2))]
    nlinarith [pi_pos]
  simpa [← mul_div_assoc, sub_eq_add_neg, neg_div] using mt h.1.mp hs

example : ∀ a' : ℝ, 1 < a' → π * a' - π * a' ^ 2 / 2 < π - π / 2 := by
  have h := (MathlibExt.Physics.griffith_energy_balance (E := 1) (γ := π / 2)
    (by norm_num) (div_pos pi_pos (by norm_num))).2 1 1 (by norm_num) (by norm_num)
  have hs : √(2 * 1 * (π / 2) / (π * 1)) ≤ (1 : ℝ) := by
    norm_num [← mul_div_assoc, pi_ne_zero]
  simpa [← mul_div_assoc, sub_eq_add_neg, neg_div] using h.1.mpr hs

example : ∀ a' : ℝ, 2 < a' → π * a' - π * a' ^ 2 / 2 < π * 2 - π * (2 : ℝ) ^ 2 / 2 := by
  have h := (MathlibExt.Physics.griffith_energy_balance (E := 1) (γ := π / 2)
    (by norm_num) (div_pos pi_pos (by norm_num))).2 2 1 (by norm_num) (by norm_num)
  have hs : √(2 * 1 * (π / 2) / (π * 2)) ≤ (1 : ℝ) := by
    rw [sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1)]
    rw [div_le_iff₀ (mul_pos pi_pos (by norm_num))]
    nlinarith [pi_pos]
  simpa [← mul_div_assoc, sub_eq_add_neg, neg_div] using h.1.mpr hs

example :
    ¬ (∀ a' : ℝ, 1 < a' → π * a' - π * (1 / 2 : ℝ) ^ 2 * a' ^ 2 / 2 <
      π - π * (1 / 2 : ℝ) ^ 2 / 2) ∧ ¬ π ≤ π * (1 / 2 : ℝ) ^ 2 := by
  have h := (MathlibExt.Physics.griffith_energy_balance (E := 1) (γ := π / 2)
    (by norm_num) (div_pos pi_pos (by norm_num))).2 1 (1 / 2) (by norm_num) (by norm_num)
  have hs : ¬ √(2 * 1 * (π / 2) / (π * 1)) ≤ (1 / 2 : ℝ) := by
    norm_num [← mul_div_assoc, pi_ne_zero]
  constructor
  · simpa [← mul_div_assoc, sub_eq_add_neg, neg_div] using mt h.1.mp hs
  · simpa [← mul_div_assoc] using mt h.2.2.mp hs

example :
    (∀ a' : ℝ, 1 < a' → π * a' - π * a' ^ 2 / 2 < π - π / 2) ∧
      2 * (π / 2) ≤ π * (1 : ℝ) ^ 2 * 1 / 1 := by
  have h := (MathlibExt.Physics.griffith_energy_balance (E := 1) (γ := π / 2)
    (by norm_num) (div_pos pi_pos (by norm_num))).2 1 1 (by norm_num) (by norm_num)
  have hs : √(2 * 1 * (π / 2) / (π * 1)) ≤ (1 : ℝ) := by norm_num [← mul_div_assoc, pi_ne_zero]
  constructor
  · simpa [← mul_div_assoc, sub_eq_add_neg, neg_div] using h.1.mpr hs
  · exact h.2.2.mpr hs

example :
    (∀ a' : ℝ, 1 < a' → π * a' - π * (2 : ℝ) ^ 2 * a' ^ 2 / 2 < π - π * (2 : ℝ) ^ 2 / 2) ∧
      π ≤ π * (2 : ℝ) ^ 2 := by
  have h := (MathlibExt.Physics.griffith_energy_balance (E := 1) (γ := π / 2)
    (by norm_num) (div_pos pi_pos (by norm_num))).2 1 2 (by norm_num) (by norm_num)
  have hs : √(2 * 1 * (π / 2) / (π * 1)) ≤ (2 : ℝ) := by norm_num [← mul_div_assoc, pi_ne_zero]
  constructor
  · simpa [← mul_div_assoc, sub_eq_add_neg, neg_div] using h.1.mpr hs
  · simpa [← mul_div_assoc] using h.2.2.mpr hs

example : -deriv (fun a : ℝ => -(π * (2 : ℝ) ^ 2 * a ^ 2) / 2) 3 = 12 * π := by
  have h := (MathlibExt.Physics.griffith_energy_balance (E := 1) (γ := π / 2)
    (by norm_num) (div_pos pi_pos (by norm_num))).2 3 2 (by norm_num) (by norm_num)
  calc
    -deriv (fun a : ℝ => -(π * (2 : ℝ) ^ 2 * a ^ 2) / 2) 3 = π * (2 : ℝ) ^ 2 * 3 := by
      simpa using h.2.1
    _ = 12 * π := by ring

end MathlibExtTest.Physics.GriffithEnergyBalance
