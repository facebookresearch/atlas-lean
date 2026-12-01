/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SetFamily.SunflowerBoundForms

/-! # Tests for the sunflower bounds with an unspecified constant -/

open Finset MathlibExt.Combinatorics.SetFamily.SunflowerLemma

namespace MathlibExtTest.Combinatorics.SetFamily.SunflowerBoundForms

-- Rao's form applies to families of finite sets of an infinite type such as `ℕ`.
example : ∃ C : ℝ, ∀ (ℓ : ℕ) (F : Finset (Finset ℕ)), (∀ A ∈ F, #A = ℓ) →
    (C * 3 * Real.log (ℓ * 3)) ^ ℓ < #F → ∃ S ⊆ F, #S = 3 ∧ IsDeltaSystem S := by
  obtain ⟨C, hC⟩ := exists_const_isDeltaSystem_of_log_mul_pow_lt_card.{0}
  exact ⟨C, fun ℓ F hF h => hC 3 ℓ F hF (by exact_mod_cast h)⟩

-- The form of Bell, Chueluecha and Warnke, with "at least" and `r, ℓ ≥ 2`.
example : ∃ C : ℝ, ∀ F : Finset (Finset ℕ), (∀ A ∈ F, #A = 2) →
    (C * 2 * Real.log 2) ^ 2 ≤ #F → ∃ S ⊆ F, #S = 2 ∧ IsDeltaSystem S := by
  obtain ⟨C, hC⟩ := exists_const_isDeltaSystem_of_log_pow_le_card.{0}
  exact ⟨C, fun F hF h => hC 2 2 le_rfl le_rfl F hF (by exact_mod_cast h)⟩

end MathlibExtTest.Combinatorics.SetFamily.SunflowerBoundForms
