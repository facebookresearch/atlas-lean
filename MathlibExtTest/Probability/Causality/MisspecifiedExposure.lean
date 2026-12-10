/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Causality.MisspecifiedExposure
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Testing design dependence with fixed exposure marginals

There are two binary treatments and two units. The first treatment determines both exposure
labels; the second determines both outcomes, with responses of size two and six. Changing the
probability that the treatments agree changes the conditional means without changing either
exposure probability. Perfect agreement gives support-wise but not design-free sufficiency.
-/

namespace MathlibExtTest.Probability.Causality.MisspecifiedExposure

open MathlibExt.Probability.Causality MeasureTheory

private abbrev Rate := Set.Icc (0 : ℝ) 1

private noncomputable def weight (q : Rate) (z : Bool × Bool) : ℝ :=
  if z.1 = z.2 then q.val / 2 else (1 - q.val) / 2

private theorem weight_nonneg (q : Rate) (z : Bool × Bool) : 0 ≤ weight q z := by
  unfold weight
  split
  · exact div_nonneg q.property.1 (by norm_num)
  · exact div_nonneg (sub_nonneg.mpr q.property.2) (by norm_num)

private noncomputable def design (q : Rate) : PMF (Bool × Bool) :=
  PMF.ofFintype (fun z => ENNReal.ofReal (weight q z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => weight_nonneg q z)]
    suffices ∑ z, weight q z = 1 by rw [this, ENNReal.ofReal_one]
    simp [Fintype.sum_prod_type, weight]
    ring)

private theorem pointMass (q : Rate) (z : Bool × Bool) : ((design q) z).toReal = weight q z :=
  ENNReal.toReal_ofReal (weight_nonneg q z)

private def label (_i : Bool) (z : Bool × Bool) : Bool := z.1

private def response (i : Bool) : ℝ := if i then 6 else 2

private def outcome (i : Bool) (z : Bool × Bool) : ℝ := if z.2 then response i else 0

private theorem exposureMass (q : Rate) (i d : Bool) :
    exposureProbability label (design q) i d = 1 / 2 := by
  rw [exposureProbability_eq_sum]
  cases d <;> simp [Fintype.sum_prod_type, label, pointMass, weight] <;> ring

private theorem conditionalOutcome (q : Rate) (i d : Bool) :
    expectedExposureOutcome label (design q) outcome i d =
      (if d then q.val else 1 - q.val) * response i := by
  rw [expectedExposureOutcome_eq_sum_div, exposureMass]
  cases d <;> simp [Fintype.sum_prod_type, label, pointMass, weight, outcome] <;> ring

private theorem effect (q : Rate) :
    expectedExposureEffect label (design q) outcome true false = 4 * (2 * q.val - 1) := by
  simp [expectedExposureEffect, conditionalOutcome, response]
  ring

private noncomputable def independent : Rate := ⟨1 / 2, by constructor <;> norm_num⟩

private noncomputable def correlated : Rate := ⟨3 / 4, by constructor <;> norm_num⟩

-- Changing only the design changes the target, although all marginal exposure probabilities stay ½.
example : expectedExposureEffect label (design independent) outcome true false = 0 ∧
    expectedExposureEffect label (design correlated) outcome true false = 2 := by
  norm_num [effect, independent, correlated]

-- Both assignments have positive mass, identical labels, and distinct outcomes and errors.
example : design correlated (true, false) ≠ 0 ∧ design correlated (true, true) ≠ 0 ∧
    label false (true, false) = label false (true, true) ∧
    outcome false (true, false) ≠ outcome false (true, true) ∧
    exposureSpecificationError label (design correlated) outcome false (true, false) = -(3 / 2) ∧
    exposureSpecificationError label (design correlated) outcome false (true, true) = 1 / 2 := by
  simp only [exposureSpecificationError, conditionalOutcome]
  norm_num [outcome, response, label, design, weight, correlated, ENNReal.ofReal_eq_zero]

-- The headline theorem applies to the actual observed statistic in this misspecified design.
example : ∫ z, (exposureHTTotal label (design correlated) outcome true z -
    exposureHTTotal label (design correlated) outcome false z) / 2 ∂(design correlated).toMeasure =
      2 := by
  have hpos (i d : Bool) : 0 < exposureProbability label (design correlated) i d := by
    rw [exposureMass]
    norm_num
  have h := integral_exposureHTTotal_contrast label (design correlated) outcome true false
    (fun i => hpos i true) (fun i => hpos i false)
    (fun _ => Integrable.of_finite) (fun _ => Integrable.of_finite)
  norm_num [effect, correlated] at h ⊢
  exact h

private def diagonal : Rate := ⟨1, by constructor <;> norm_num⟩

private def fixedOutcome (i d : Bool) : ℝ := if d then response i else 0

-- With agreement probability one, the mapping still fails global sufficiency. Agreement
-- on the two supported assignments is enough to recover the fixed-potential contrast.
example : ¬ExposureSufficiency label outcome ∧
    expectedExposureEffect label (design diagonal) outcome true false = 4 := by
  constructor
  · intro h
    have bad := h false (false, false) (false, true) rfl
    norm_num [outcome, response] at bad
  · have agrees (i : Bool) (z : Bool × Bool) (hz : design diagonal z ≠ 0) :
        outcome i z = fixedOutcome i (label i z) := by
      obtain ⟨x, y⟩ := z
      cases x <;> cases y <;> simp_all [design, weight, diagonal, outcome, fixedOutcome, label]
    rw [expectedExposureEffect_of_consistent label (design diagonal) outcome fixedOutcome agrees]
    · norm_num [fixedOutcome, response]
    all_goals
      intro i
      rw [exposureMass]
      norm_num

-- Exposure `true` is realizable but impossible under the point design. Its set average is
-- totalized to zero even though an off-support assignment in the fiber has outcome two.
example : let p : PMF (Bool × Bool) := PMF.pure (false, false)
    exposureProbability label p false true = 0 ∧
    expectedExposureOutcome label p outcome false true = 0 ∧
    label false (true, true) = true ∧ outcome false (true, true) = 2 := by
  dsimp only
  have h : exposureProbability label (PMF.pure (false, false)) false true = 0 := by
    rw [exposureProbability_eq_sum]
    norm_num [Fintype.sum_prod_type, label, PMF.pure_apply]
  rw [expectedExposureOutcome_eq_sum_div, h]
  norm_num [label, outcome, response]

end MathlibExtTest.Probability.Causality.MisspecifiedExposure
