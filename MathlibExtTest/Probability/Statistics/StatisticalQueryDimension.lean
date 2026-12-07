/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.StatisticalQueryDimension

/-! # Boundary cases for VSTAT replies and decision witnesses -/

open MeasureTheory
open scoped ENNReal
open MathlibExt.Probability.Statistics.StatisticalQueryDimension

namespace MathlibExtTest.Probability.Statistics.StatisticalQueryDimension

variable {Ω : Type*} [MeasurableSpace Ω]

-- A constant-zero query can get a negative reply; the source relation does not clip replies.
example (D : Measure Ω) [IsProbabilityMeasure D] {t : ℝ} (ht : 0 < t) :
    VSTATReply D t (fun _ => 0) (-(1 / t)) := by
  have htol : 0 ≤ (1 : ℝ) / t := div_nonneg zero_le_one ht.le
  exact ⟨inferInstance, ht, measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩, by
    simp [vstatTolerance, abs_of_nonneg htol, max_eq_left htol]⟩

-- A one-law family retains the diagonal term of the average.
example (D Q : Measure Ω) : averageCorrelation D {Q} = pairwiseCorrelation D Q Q := by
  classical
  simp [averageCorrelation]

-- The singleton alternative family is not tested at a level below one.
example (D Q : Measure Ω) {γ : ℝ} {d : ℝ≥0∞}
    (hD : IsProbabilityMeasure D) (hγ : 0 < γ) (hd : 0 < d) (hd₁ : d < 1)
    (hQ : IsCorrelationAlternative D Q) :
    IsAverageCorrelationLevel D {Q} γ d := by
  classical
  refine ⟨hD, hγ, hd, Finset.singleton_nonempty _, ?_, ?_⟩
  · intro R hR
    simpa only [Finset.mem_singleton.mp hR] using hQ
  · intro G hG _ hsize
    have hcard : G.card ≤ 1 := by simpa using Finset.card_le_card hG
    have hbound : d * (G.card : ℝ≥0∞) ≤ d := by
      have hcast : (G.card : ℝ≥0∞) ≤ 1 := by exact_mod_cast hcard
      simpa only [mul_one] using mul_le_mul_left' hcast d
    have hone : (1 : ℝ≥0∞) ≤ d * (G.card : ℝ≥0∞) := by simpa using hsize
    exact (not_lt_of_ge (hone.trans hbound) hd₁).elim

-- A witness remains valid when the decision problem gains alternatives.
example (D : Measure Ω) {A B : Set (Measure Ω)} {γ : ℝ} {d : ℝ≥0∞}
    (hw : HasDecisionDimensionWitness D A γ d) (hAB : A ⊆ B) :
    HasDecisionDimensionWitness D B γ d ∧
      decisionCorrelationDimension D A γ ≤ decisionCorrelationDimension D B γ :=
  ⟨hw.mono hAB, decisionCorrelationDimension_mono D hAB γ⟩

end MathlibExtTest.Probability.Statistics.StatisticalQueryDimension
