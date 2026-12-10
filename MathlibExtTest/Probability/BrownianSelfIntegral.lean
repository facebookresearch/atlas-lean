/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BrownianSelfIntegral
import MathlibExt.Probability.BrownianMotionExistence
import MathlibExt.Probability.OrnsteinUhlenbeck
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Tactic

/-! # Tests for Brownian self-integrals -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace MathlibExtTest.Probability.BrownianSelfIntegral

-- The two-step mesh 0, 2, 4 distinguishes the left and trapezoidal conventions before any limit.
example : let x := fun (s : ℝ≥0) (_ : Unit) ↦ (s : ℝ)
    selfLeftSum x 4 2 () = 4 ∧ selfTrapezoidSum x 4 2 () = 8 := by
  norm_num [selfLeftSum, selfTrapezoidSum, Finset.sum_range_succ]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  (hB : IsBrownianReal B P) (hm : Measurable fun p : ℝ≥0 × Ω ↦ B p.1 p.2)

-- Every version of the probability limit at T=2 differs from the existing Itô integral by one.
example (J : Ω → ℝ) (hJ : TendstoInMeasure P (selfTrapezoidSum B 2) atTop J) :
    let F := Filtration.natural B (fun t ↦ (hm.of_uncurry_left (x := t)).stronglyMeasurable)
    J =ᵐ[P] fun ω ↦ itoIntegral P F B B 2 ω + 1 := by
  intro F
  obtain ⟨_, _, hs, hd⟩ := hB.ito_stratonovich_self hm (t := 2) (by norm_num)
  change (fun ω ↦ (B 2 ω) ^ 2 / 2) =ᵐ[P] (fun ω ↦ itoIntegral P F B B 2 ω + (2 : ℝ) / 2) at hd
  exact (tendstoInMeasure_ae_unique hJ hs).trans (by norm_num at hd ⊢; exact hd)

-- On a genuine continuous Brownian realization the Itô self-integral at T=2 is centered;
-- the symmetric limit has expectation one. No L²-approximability assumption is supplied.
example : ∃ (P : Measure (ℝ≥0 → ℝ)) (B : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ)
    (F : Filtration ℝ≥0 inferInstance), IsBrownianReal B P ∧
      (∫ ω, itoIntegral P F B B 2 ω ∂P) = 0 ∧ (∫ ω, (B 2 ω) ^ 2 / 2 ∂P) = 1 := by
  obtain ⟨P, h⟩ := exists_isPreBrownianReal_eval
  have : IsProbabilityMeasure P := h.isGaussianProcess.isProbabilityMeasure
  obtain ⟨B, hm, hc, _, hB⟩ := h.exists_isBrownianReal_modification fun t ↦ measurable_pi_apply t
  have hj := measurable_uncurry_of_continuous_of_measurable hc hm
  let F := Filtration.natural B (fun t ↦ (hm t).stronglyMeasurable)
  have hi := (hB.ito_stratonovich_self hj (t := 2) (by norm_num)).1
  change itoIntegral P F B B 2 =ᵐ[P] (fun ω ↦ ((B 2 ω) ^ 2 - 2) / 2) at hi
  have hsq : (∫ ω, (B 2 ω) ^ 2 ∂P) = 2 := by
    have h' := hB.toIsPreBrownianReal.integral_sub_sq (show (0 : ℝ≥0) ≤ 2 by norm_num)
    convert h' using 1
    · apply integral_congr_ae
      filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω
      simp [hω]
    · norm_num
  have hint : Integrable (fun ω ↦ (B 2 ω) ^ 2) P :=
    ((hB.hasLaw_eval 2).hasGaussianLaw.memLp_two).integrable_sq
  refine ⟨P, B, F, hB, ?_, ?_⟩
  · rw [integral_congr_ae hi, integral_div, integral_sub hint (integrable_const _), hsq]
    norm_num
  · rw [integral_div, hsq]; norm_num

end MathlibExtTest.Probability.BrownianSelfIntegral
