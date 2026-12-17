/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.VectorMeasure.HahnCutUniqueness

open Set Filter MeasureTheory VectorMeasure SignedMeasure
open scoped symmDiff

-- A point lying on both sign sides carries no variation, not just zero signed mass.
example (ν : SignedMeasure Bool) (hp : 0 ≤[{true}] ν) (hn : ν ≤[univ] 0) :
    ν.variation {true} = 0 := by
  simpa using variation_inter_eq_zero_of_positive_negative (measurableSet_singleton true)
    MeasurableSet.univ hp hn

-- Compare a global positive cut with a singleton positive cut and extract both kinds of difference.
example (ν : SignedMeasure Bool) (hp : 0 ≤[univ] ν)
    (hq : 0 ≤[{true}] ν) (hr : ν ≤[({true} : Set Bool)ᶜ] 0) :
    ν.variation (univ \ {true}) = 0 ∧ ν.variation (({true} : Set Bool)ᶜ \ ∅) = 0 := by
  obtain ⟨h₁, _, _, h₄⟩ := hahn_four_differences_variation_zero MeasurableSet.univ
    MeasurableSet.empty hp (by simp [restrict_empty]) isCompl_top_bot
    (measurableSet_singleton true) (measurableSet_singleton true).compl hq hr isCompl_compl
  exact ⟨h₁, h₄⟩

-- Forward: even without knowing the negative sides explicitly, the symmetric difference is null.
example (ν : SignedMeasure Bool) {P Q : Set Bool} (hp : 0 ≤[P] ν) (hn : ν ≤[Pᶜ] 0)
    (hq : 0 ≤[Q] ν) (hr : ν ≤[Qᶜ] 0) : ν.variation (P ∆ Q) = 0 :=
  measure_symmDiff_eq_zero_iff.mpr
    ((hahn_cut_iff_ae_eq_variation MeasurableSet.of_discrete MeasurableSet.of_discrete hp hn).mp
      ⟨hq, hr⟩)

-- Reverse: for the zero signed measure even the full positive cut can be changed to the empty cut.
example : 0 ≤[(∅ : Set Bool)] (0 : SignedMeasure Bool) ∧
    (0 : SignedMeasure Bool) ≤[(∅ : Set Bool)ᶜ] 0 := by
  apply (hahn_cut_iff_ae_eq_variation MeasurableSet.univ MeasurableSet.empty le_rfl le_rfl).mpr
  exact ae_eq_set.mpr (by simp)
