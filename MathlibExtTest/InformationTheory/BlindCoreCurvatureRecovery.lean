/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BlindCoreCurvatureRecovery
import Mathlib.Tactic

open InformationTheory Real

-- With no data below squared radius one and both budgets one, even the
-- full exterior profile cannot guarantee error five.
example (T : (ℝ → ℝ) → ℝ) : ¬∀ (Y : ℝ → ℝ) (u v : ℝ),
    (∀ z≥(1:ℝ),|Y z-(u+v*z)|≤1+z^2) → |T Y-v|≤5 := by
  intro bound
  have h := (blind_core_curvature_recovery 1 1 1 zero_le_one zero_lt_one zero_lt_one).2.2
    (show ∃ T : (ℝ → ℝ) → ℝ,∀ Y u v,
      (∀ z≥(1:ℝ),|Y z-(u+v*z)|≤1+1*z^2) → |T Y-v|≤5 from ⟨T,by simpa using bound⟩)
  norm_num at h
