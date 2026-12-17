/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Kinetics.ButlerVolmer

/-!
# Butler–Volmer regression checks

Use signed currents, unequal coefficients, and nonzero overpotentials to distinguish the two
branches. The logarithmic example has exact rational currents and needs no approximation.
-/

@[expose] public section

namespace Domains.Chemistry.Kinetics.ButlerVolmer

-- At equilibrium the signed partial currents cancel, even when the coefficients differ.
private theorem equilibrium_example : anodicCurrentDensity 5 (2 / 3) 2 3 0 = 5 ∧
    cathodicCurrentDensity 5 (1 / 3) 2 3 0 = -5 ∧
    |cathodicCurrentDensity 5 (1 / 3) 2 3 0| = 5 ∧
    netCurrentDensity 5 (2 / 3) (1 / 3) 2 3 0 = 0 := by
  norm_num [anodicCurrentDensity, cathodicCurrentDensity, netCurrentDensity]

-- For a symmetric pair at negative overpotential, check the sign and the factor of two.
private theorem symmetric_example :
    netCurrentDensity 3 (1 / 2) (1 / 2) 2 3 (-1) = -(6 * Real.sinh 3) := by
  rw [netCurrentDensity, Real.sinh_eq]
  norm_num
  ring

-- A complementary pair has the unscaled exponential law for every overpotential.
private theorem complementary_ratio_example (α η : ℝ) :
    anodicCurrentDensity 3 (1 - α) 1 2 η / |cathodicCurrentDensity 3 α 1 2 η| =
      Real.exp (2 * η) := by
  rw [anodic_div_abs_cathodic (by norm_num), sub_add_cancel]
  norm_num

-- Each coefficient lies strictly between zero and one, but their sum is 3/2 rather than one.
-- At unit overpotential the ratio therefore differs from exp(1), not just at an unspecified point.
private theorem noncomplementary_counterexample :
    anodicCurrentDensity 2 (3 / 4) 1 1 1 / |cathodicCurrentDensity 2 (3 / 4) 1 1 1| ≠
      Real.exp 1 := by
  rw [anodic_div_abs_cathodic (by norm_num)]
  intro h
  have he := Real.exp_injective h
  norm_num at he

-- An unequal-coefficient equilibrium slope: 3 * (1/2 + 1/4) * 2 * 4 = 18.
private theorem equilibrium_slope_example :
    deriv (netCurrentDensity 3 (1 / 2) (1 / 4) 2 4) 0 = 18 := by
  rw [deriv_netCurrentDensity_zero]
  norm_num

-- At η = log 2 the two exponentials are 2 and 1/4. Exchange current per site 2 and site density
-- 3 therefore give reduction current -7/2 per site and oxidation current density 21/2.
private theorem bazant_conversion_example : reductionCurrent 2 1 2 1 1 (Real.log 2) = -(7 / 2) ∧
    netCurrentDensity 6 1 2 1 1 (Real.log 2) = 21 / 2 ∧
    netCurrentDensity 6 1 2 1 1 (Real.log 2) = -3 * reductionCurrent 2 1 2 1 1 (Real.log 2) := by
  have h₂ : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have h₄ : Real.exp (-(2 * Real.log 2)) = 1 / 4 := by
    rw [Real.exp_neg, two_mul, Real.exp_add, h₂]
    norm_num
  norm_num [netCurrentDensity, reductionCurrent, h₂, h₄]

-- Symmetric inverse with F = R = T = 1 and n = 2: the overpotential arsinh (-5 / 6) carries the
-- signed current density -5, and the inverse recovers the overpotential -3.
private theorem symmetric_inverse_example :
    netCurrentDensity 3 (1 / 2) (1 / 2) 2 (1 / (1 * 1))
        (2 * 1 * 1 / (2 * 1) * Real.arsinh (-5 / (2 * 3))) = -5 ∧
      2 * 1 * 1 / (2 * 1) *
        Real.arsinh (netCurrentDensity 3 (1 / 2) (1 / 2) 2 (1 / (1 * 1)) (-3) / (2 * 3)) = -3 :=
  ⟨netCurrentDensity_half_half_arsinh (by norm_num) one_pos one_pos one_pos two_pos _,
    arsinh_netCurrentDensity_half_half (by norm_num) one_pos one_pos one_pos two_pos _⟩

-- Unequal coefficients 3/4 and 1/4: a negative current density is reached at exactly one
-- overpotential, and that overpotential is negative.
private theorem unequal_inverse_example :
    ∃! η : ℝ, netCurrentDensity 2 (3 / 4) (1 / 4) 1 1 η = -7 := by
  exact (bijective_netCurrentDensity (by norm_num) (by norm_num) (by norm_num) one_pos
    one_pos).existsUnique _

private theorem unequal_inverse_sign_example {η : ℝ}
    (h : netCurrentDensity 2 (3 / 4) (1 / 4) 1 1 η = -7) : η < 0 := by
  rw [← netCurrentDensity_neg_iff (j₀ := 2) (αₐ := 3 / 4) (α_c := 1 / 4) (n := 1) (f := 1)
    (by norm_num) (by norm_num) (by norm_num) one_pos one_pos, h]
  norm_num

end Domains.Chemistry.Kinetics.ButlerVolmer
