/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.BrownianBridgeClock
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Brownian bridge clock and transitions: pinning, second moments and prediction -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory

namespace MathlibExtTest.Probability.BrownianBridgeClock

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
private noncomputable abbrev half : Iio (1 : ℝ≥0) := ⟨1 / 2, by norm_num⟩
private noncomputable abbrev threeQ : Iio (1 : ℝ≥0) := ⟨3 / 4, by norm_num⟩
private abbrev Y (t : Iio (1 : ℝ≥0)) := pinnedUnitBridge W ⟨t, t.property.le⟩
private abbrev F (hm : ∀ t, Measurable (W t)) := Filtration.natural (Y (W := W)) (fun t ↦
  ((hm t).sub (measurable_const.mul (hm 1))).stronglyMeasurable)

-- Pinning is exact at the terminal time, unlike boundedness of the rescaled process before it.
example (ω : Ω) : pinnedUnitBridge W ⟨1, le_rfl⟩ ω = 0 := by simp [pinnedUnitBridge]

example (hW : IsBrownianReal W P) (hm : ∀ t, Measurable (W t)) :
    (∫ ω, (Y (W := W) half ω / (1 / 2)) ^ 2 ∂P) = 1 ∧
    (∫ ω, (Y (W := W) threeQ ω / (1 / 4)) ^ 2 ∂P) = 3 := by
  have h := (hW.pinnedUnitBridge_martingale hm).2.1
  constructor
  · convert (h half).2 using 1 <;> norm_num [half]
  · convert (h threeQ).2 using 1 <;> norm_num [threeQ]

private lemma gaussian_second (m : ℝ) (v : ℝ≥0) : (∫ y, y ^ 2 ∂gaussianReal m v) = m ^ 2 + v := by
  have h := variance_eq_sub (IsGaussian.hasGaussianLaw_id (μ := gaussianReal m v)).memLp_two
  simp only [variance_id_gaussianReal, Pi.pow_apply, id_eq, integral_id_gaussianReal] at h
  linarith

-- Predict a nonlinear payoff using the full past. At 1/2 to 3/4 the transition mean is
-- half the current bridge value and the fresh variance is 1/8.
example (hW : IsBrownianReal W P) (hm : ∀ t, Measurable (W t)) :
    P[fun ω ↦ (Y (W := W) threeQ ω) ^ 2 | F hm half] =ᵐ[P]
      fun ω ↦ ((1 / 2 : ℝ) * Y (W := W) half ω) ^ 2 + 1 / 8 := by
  have hL (t) := (hW.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hi : MemLp (Y (W := W) threeQ) 2 P :=
    (hL threeQ).sub ((hL 1).const_mul _)
  have hs : half ≤ threeQ := by
    change (1 / 2 : ℝ≥0) ≤ 3 / 4
    apply NNReal.coe_le_coe.mp; norm_num
  have h := hW.pinnedUnitBridge_transition hm hs (fun y ↦ y ^ 2) (by fun_prop) hi.integrable_sq
  let c : ℝ := (1 - ((threeQ : ℝ≥0) : ℝ)) / (1 - ((half : ℝ≥0) : ℝ))
  let v := (threeQ.val - half.val) * (1 - threeQ.val) / (1 - half.val)
  have hc : c = 1 / 2 := by norm_num [c, threeQ, half]
  have hv : (v : ℝ) = 1 / 8 := by
    simp only [v, NNReal.coe_div, NNReal.coe_mul,
      NNReal.coe_sub (show half.val ≤ threeQ.val from hs),
      NNReal.coe_sub threeQ.property.le, NNReal.coe_sub half.property.le, NNReal.coe_one]
    norm_num [threeQ, half]
  refine h.trans (ae_of_all _ fun ω ↦ ?_)
  change (∫ y, y ^ 2 ∂gaussianReal (c * Y (W := W) half ω) v) = _
  rw [gaussian_second, hc, hv]

-- With no elapsed time, the variance collapses to zero. This also covers discontinuous payoffs.
example (hW : IsBrownianReal W P) (hm : ∀ t, Measurable (W t))
    (t : Iio (1 : ℝ≥0)) (f : ℝ → ℝ) (hf : Measurable f)
    (hi : Integrable (fun ω ↦ f (Y (W := W) t ω)) P) :
    P[fun ω ↦ f (Y (W := W) t ω) | F hm t] =ᵐ[P] fun ω ↦ f (Y (W := W) t ω) := by
  have h := hW.pinnedUnitBridge_transition hm (s := t) (t := t) le_rfl f hf hi
  have ht : ((t : ℝ≥0) : ℝ) < 1 := t.property
  simpa only [tsub_self, zero_mul, zero_div, div_self (sub_ne_zero_of_ne ht.ne'), one_mul,
    gaussianReal_zero_var, integral_dirac] using h

end MathlibExtTest.Probability.BrownianBridgeClock
