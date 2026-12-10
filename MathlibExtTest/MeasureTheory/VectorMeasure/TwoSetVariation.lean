/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.VectorMeasure.TwoSetVariation

open Set MeasureTheory
open scoped ENNReal

private noncomputable def charges : SignedMeasure Bool :=
  VectorMeasure.dirac false (1 : ℝ) + VectorMeasure.dirac true (-1 : ℝ)

-- One cut works for both subsets, not a cut selected separately for each one.
example : ∃ H : Set Bool, MeasurableSet H ∧
    charges ({false} ∩ H) = charges.toJordanDecomposition.posPart.real {false} ∧
    charges ({true} ∩ Hᶜ) = -charges.toJordanDecomposition.negPart.real {true} := by
  obtain ⟨H, hm, h⟩ := charges.exists_cut_jordan_masses
  exact ⟨H, hm, (h _ (.singleton false)).1, (h _ (.singleton true)).2⟩

-- On the one-atom event both extremal masses are realized by subsets of that same event.
example : (∃ A ⊆ ({false} : Set Bool), MeasurableSet A ∧
    charges A = charges.toJordanDecomposition.posPart.real {false}) ∧
    (∃ B ⊆ ({false} : Set Bool), MeasurableSet B ∧
    charges B = -charges.toJordanDecomposition.negPart.real {false}) := by
  obtain ⟨hp, hn⟩ := charges.isGreatest_isLeast_subset_apply (.singleton false)
  exact ⟨hp.1, hn.1⟩

-- Cancellation of the two scalar charges does not lower their contribution to total variation.
example : (2 : ℝ≥0∞) ≤ charges.variation univ := by
  apply (charges.isGreatest_twoSet_variation MeasurableSet.univ).2
  refine ⟨{false}, {true}, .singleton _, .singleton _, by simp, subset_univ _, ?_⟩
  norm_num [charges, add_apply]

-- On a one-point space the textbook supremum is the variation, by attainment.
example (ν : SignedMeasure Unit) :
    sSup {r : ℝ≥0∞ | ∃ A B : Set Unit, MeasurableSet A ∧ MeasurableSet B ∧ Disjoint A B ∧
      A ∪ B ⊆ univ ∧ ‖ν A‖ₑ + ‖ν B‖ₑ = r} = ν.variation univ :=
  (ν.isGreatest_twoSet_variation MeasurableSet.univ).csSup_eq
