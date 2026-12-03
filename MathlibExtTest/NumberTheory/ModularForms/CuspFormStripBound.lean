/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ModularForms.CuspFormStripBound

/-! Tests for `MathlibExt.NumberTheory.ModularForms.CuspFormStripBound`. -/

open Complex CongruenceSubgroup
open UpperHalfPlane hiding I

namespace MathlibExtTest.CuspFormStripBound

variable (N : ℕ) [NeZero N] (f : CuspForm (Gamma0 N) 2)

example (A : ℝ) :
    ∃ C : ℝ, ∀ w : ℂ, |w.im| ≤ 1 / 2 →
      ‖f (ofComplex (I * (((√(N : ℝ))⁻¹ : ℝ) : ℂ) * cexp (-w)))‖ ≤
        C * Real.exp (-A * |w.re|) :=
  CuspForm.exists_norm_comp_I_mul_exp_neg_le N f A

-- On the real line `w = u`, the bound decays in both directions.
example : ∃ C : ℝ, ∀ u : ℝ,
    ‖f (ofComplex (I * (((√(N : ℝ))⁻¹ : ℝ) : ℂ) * cexp (-(u : ℂ))))‖ ≤
      C * Real.exp (-|u|) := by
  obtain ⟨C, hC⟩ := CuspForm.exists_norm_comp_I_mul_exp_neg_le N f 1
  exact ⟨C, fun u ↦ by simpa using hC u (by simp)⟩

end MathlibExtTest.CuspFormStripBound
