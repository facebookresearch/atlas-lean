/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.Beltrami
import Mathlib.Tactic.NormNum

open Complex Complex.Beltrami
open scoped ComplexConjugate

noncomputable section

-- Reflection reverses orientation although Lean's totalized quotient evaluates to zero.
example : dz conjCLE.toContinuousLinearMap = 0 ∧
    coefficient conjCLE.toContinuousLinearMap = 0 ∧
    conjCLE.toContinuousLinearMap.toLinearMap.det = -1 := by
  refine ⟨?_, ?_, Complex.det_conjAe⟩ <;>
    norm_num [dz, dbar, coefficient, conjCLE_apply, I_mul_I]

-- A rank-one projection is the strict boundary, not an admissible map.
example : coefficient (ofRealCLM.comp reCLM) = 1 ∧ (ofRealCLM.comp reCLM).toLinearMap.det = 0 := by
  constructor
  · norm_num [coefficient, dz, dbar]
  · rw [det_eq]
    simp [dz, dbar]

-- A reflected, unequal stretch has a defined coefficient strictly outside the unit disk.
example : coefficient (reCLM.smulRight (3 : ℂ) - imCLM.smulRight I) = 2 := by
  norm_num [coefficient, dz, dbar, I_mul_I]

-- Positive anisotropic stretching has nonzero coefficient, unlike a similarity.
private def stretch : ℂ →L[ℝ] ℂ := reCLM.smulRight (3 : ℂ) + imCLM.smulRight I

example : coefficient stretch = 1 / 2 := by
  norm_num [coefficient, dz, dbar, stretch, I_mul_I]

-- Successive stretches along the same axis attain the composition bound: 3 times 3 gives 9.
example : coefficient (stretch.comp stretch) = 4 / 5 := by
  norm_num [coefficient, dz, dbar, stretch, I_mul_I]

example : dilatation stretch = 3 := by
  have h : coefficient stretch = 1 / 2 := by norm_num [coefficient, dz, dbar, stretch, I_mul_I]
  norm_num [dilatation, h, norm_div]
