/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Measure.CoarseningDensity

open Set Filter MeasureTheory Measure
open scoped ENNReal

local notation "coarseBool" => (bot_le : (⊥ : MeasurableSpace Bool) ≤ ⊤)

-- Two different Dirac masses on the full space have the same total mass. After coarsening,
-- their derivative therefore equals one, including at the atom of the reference measure.
example : ((dirac true).trim coarseBool).rnDeriv ((dirac false).trim coarseBool) false = 1 := by
  have h := ae_eq_of_ae_eq_trim (rnDeriv_trim_bot_ae_eq_mass_ratio (dirac true) (dirac false))
  simpa [EventuallyEq] using h

-- The numerator need not be finite. Counting mass on the naturals gives an infinite ratio.
example : let h : (⊥ : MeasurableSpace ℕ) ≤ ⊤ := bot_le
    ((count : Measure ℕ).trim h).rnDeriv ((dirac 0).trim h) 0 = ∞ := by
  have hh := ae_eq_of_ae_eq_trim (rnDeriv_trim_bot_ae_eq_mass_ratio (count : Measure ℕ) (dirac 0))
  have hm : (count : Measure ℕ) univ = ∞ := count_apply_infinite infinite_univ
  simpa [hm, EventuallyEq] using hh

-- Both endpoint values of the fine derivative and both values on the trivial σ-algebra.
example : let μ := (count : Measure Bool); let ν := dirac true
    ν.rnDeriv μ true = 1 ∧ ν.rnDeriv μ false = 0 ∧
      (ν.trim coarseBool).rnDeriv (μ.trim coarseBool) true = 1 / 2 ∧
      (ν.trim coarseBool).rnDeriv (μ.trim coarseBool) false = 1 / 2 := by
  obtain ⟨_, h, k, _⟩ := dirac_count_density_changes_on_coarsening
  exact ⟨by simpa using h true, by simpa using h false, k true, k false⟩

-- The mismatch is not a matter of choosing unequal values on an exceptional null set.
example : ¬((dirac true).rnDeriv (count : Measure Bool) =
    ((dirac true).trim coarseBool).rnDeriv ((count : Measure Bool).trim coarseBool)) := by
  intro he
  exact dirac_count_density_changes_on_coarsening.2.2.2 (EventuallyEq.of_eq he)
