/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.GenerosityEquilibrium
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GameTheory.GenerosityEquilibrium

open MathlibExt.GameTheory.GenerosityEquilibrium

-- The untruncated affine expression is negative at this threshold.
example : response (16 / 3) (1 / 8) = 0 := by
  norm_num [response]

example : response (16 / 3) 0 = 0 := response_zero _

example : IsEquilibrium 3 0 := isEquilibrium_zero 3

example : ¬ IsEquilibrium 3 (1 / 2) := by
  intro h
  have h₀ := equilibrium_eq_zero_of_lt_four (by norm_num) (by norm_num) h
  norm_num at h₀

-- The critical parameter has a single positive equilibrium, not two distinct ones.
example : IsEquilibrium 4 (1 / 2) :=
  (positive_equilibrium_four_iff.mpr rfl).2

example : ¬ IsEquilibrium 4 (1 / 4) := by
  intro h
  have h' := positive_equilibrium_four_iff.mp ⟨by norm_num, h⟩
  norm_num at h'

private theorem gap_value : rootGap (16 / 3) = 1 / 4 := by
  rw [rootGap, show (1 / 4 - 1 / (16 / 3) : ℝ) = (1 / 4) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]

-- Both roots are attained and the interval between them is not all fixed.
example : IsEquilibrium (16 / 3) (1 / 4) ∧ IsEquilibrium (16 / 3) (3 / 4) := by
  constructor
  · exact ((positive_equilibrium_iff (by norm_num)).mpr
      ⟨by norm_num, Or.inl (by norm_num [lower, gap_value])⟩).2
  · exact ((positive_equilibrium_iff (by norm_num)).mpr
      ⟨by norm_num, Or.inr (by norm_num [upper, gap_value])⟩).2

example : ¬ IsEquilibrium (16 / 3) (1 / 2) := by
  norm_num [IsEquilibrium, Set.mem_Icc, response]

-- The upper response moves toward the equilibrium without staying put.
example : (3 / 4 : ℝ) < response (16 / 3) (7 / 8) ∧ response (16 / 3) (7 / 8) < 7 / 8 := by
  norm_num [response]

-- The lower response moves a nearby fraction upward and away from the equilibrium.
example : (5 / 16 : ℝ) < response (16 / 3) (5 / 16) := by
  norm_num [response]

end MathlibExtTest.GameTheory.GenerosityEquilibrium
