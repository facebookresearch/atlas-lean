/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Normed.NonuniqueHahnBanach

open MeasureTheory

-- Uniqueness of norm-preserving extensions fails for `L¹` of counting measure on two points.
example : ¬ ∀ (Y : Submodule ℝ (Lp ℝ 1 (Measure.count : Measure (Fin 2)))) (f : Y →L[ℝ] ℝ)
    (F₁ F₂ : Lp ℝ 1 (Measure.count : Measure (Fin 2)) →L[ℝ] ℝ),
    (∀ y : Y, F₁ y = f y) → (∀ y : Y, F₂ y = f y) → ‖F₁‖ = ‖f‖ → ‖F₂‖ = ‖f‖ → F₁ = F₂ := by
  intro h
  obtain ⟨Y, f, F₁, F₂, hf, hne, h₁, h₂, hn₁, hn₂⟩ :=
    NonuniqueHahnBanach.exists_two_norm_one_extensions
  exact hne (h Y f F₁ F₂ h₁ h₂ (hn₁.trans hf.symm) (hn₂.trans hf.symm))

-- The set of norm-one extensions of the functional is not a subsingleton.
example : ∃ (Y : Submodule ℝ (Lp ℝ 1 (Measure.count : Measure (Fin 2)))) (f : Y →L[ℝ] ℝ),
    ¬ Set.Subsingleton {F : Lp ℝ 1 (Measure.count : Measure (Fin 2)) →L[ℝ] ℝ |
      (∀ y : Y, F y = f y) ∧ ‖F‖ = 1} := by
  obtain ⟨Y, f, F₁, F₂, -, hne, h₁, h₂, hn₁, hn₂⟩ :=
    NonuniqueHahnBanach.exists_two_norm_one_extensions
  exact ⟨Y, f, fun hs ↦ hne (hs ⟨h₁, hn₁⟩ ⟨h₂, hn₂⟩)⟩
