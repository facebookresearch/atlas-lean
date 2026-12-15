/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Compensated
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.EventJumpHold
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# The generator of an event-driven jump chain

Draft. For the jump law of event rates and successors, the holding rate times the mean of
`g(ξ y)` under the step law is the generator sum `∑ e, rate e y * g (succ e y)`.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open MeasureTheory ProbabilityTheory Filter Set
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion MathlibExt.Probability.Process
open scoped ENNReal

namespace Generator

variable {S E : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] [Fintype E]

omit [Countable S] [MeasurableSingletonClass S] in
theorem map_eval_stepMeasure (P : S → PMF S) (y : S) :
    (JumpHold.stepMeasure P).map (fun e : (S → S) × ℝ => e.1 y) = (P y).toMeasure := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have h1 : (fun e : (S → S) × ℝ => e.1 y) = (fun f : S → S => f y) ∘ Prod.fst := rfl
  rw [h1, ← Measure.map_map (measurable_pi_apply y) measurable_fst, JumpHold.stepMeasure,
    Measure.map_fst_prod, measure_univ, one_smul, Measure.infinitePi_map_eval]

/-- The mean of `g` at the next state. -/
theorem integral_eval_stepMeasure (P : S → PMF S) (y : S) (g : S → ℝ) :
    ∫ e, g (e.1 y) ∂JumpHold.stepMeasure P = ∫ z, g z ∂(P y).toMeasure := by
  rw [← map_eval_stepMeasure P y]
  exact (integral_map ((measurable_pi_apply y).comp measurable_fst).aemeasurable
    (measurable_of_countable g).aestronglyMeasurable).symm

/-- **The generator identity.** -/
theorem holdRate_mul_integral (rate : E → S → ℝ) (succ : E → S → S)
    (h_nn : ∀ e x, 0 ≤ rate e x) (y : S) (g : S → ℝ) :
    EventJumpHold.holdRate rate y *
      ∫ e, g (e.1 y) ∂JumpHold.stepMeasure (EventJumpHold.jumpPMF rate succ h_nn) =
      ∑ e, rate e y * (g (succ e y) - g y) + EventJumpHold.holdRate rate y * g y := by
  rw [integral_eval_stepMeasure]
  by_cases h : EventJumpHold.totalRate rate y = 0
  · have hz : ∀ e, rate e y = 0 := fun e => by
      have hsum : ∑ e, rate e y = 0 := h
      exact (Finset.sum_eq_zero_iff_of_nonneg fun e _ => h_nn e y).1 hsum e (Finset.mem_univ e)
    simp only [EventJumpHold.jumpPMF, h, ↓reduceDIte, PMF.toMeasure_pure, integral_dirac, hz,
      zero_mul, Finset.sum_const_zero, zero_add]
  · simp only [EventJumpHold.jumpPMF, h, ↓reduceDIte]
    let : MeasurableSpace E := ⊤
    have : MeasurableSingletonClass E := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
    rw [← PMF.toMeasure_map _ _ (measurable_of_countable _), integral_map
      (measurable_of_countable _).aemeasurable (measurable_of_countable g).aestronglyMeasurable,
      PMF.integral_eq_sum, EventJumpHold.holdRate_eq_totalRate_of_totalRate_ne_zero rate y h]
    have htot : EventJumpHold.totalRate rate y = ∑ e, rate e y := rfl
    have hpos : 0 < EventJumpHold.totalRate rate y :=
      lt_of_le_of_ne (Finset.sum_nonneg fun e _ => h_nn e y) (Ne.symm h)
    simp only [EventJumpHold.eventPMF, PMF.ofFintype_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    have : ∀ e, EventJumpHold.totalRate rate y *
        ((ENNReal.ofReal (rate e y / EventJumpHold.totalRate rate y)).toReal * g (succ e y)) =
        rate e y * g (succ e y) := fun e => by
      rw [ENNReal.toReal_ofReal (div_nonneg (h_nn e y) hpos.le)]
      field_simp
    rw [Finset.sum_congr rfl fun e _ => this e]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← htot]
    ring

/-- The holding rate times the drift is the generator applied to `f`. -/
theorem holdRate_mul_drift (rate : E → S → ℝ) (succ : E → S → S)
    (h_nn : ∀ e x, 0 ≤ rate e x) (f : S → ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (y : S)
    (hjump : ∀ e, |f (succ e y) - f y| ≤ κ) :
    EventJumpHold.holdRate rate y *
      Compensated.drift (EventJumpHold.jumpPMF rate succ h_nn) f κ y =
      ∑ e, rate e y * (f (succ e y) - f y) := by
  unfold Compensated.drift
  rw [holdRate_mul_integral rate succ h_nn y (fun z => Compensated.clamp κ (f z - f y))]
  simp only [sub_self, Compensated.clamp_of_abs_le (show |(0 : ℝ)| ≤ κ by simpa using hκ),
    mul_zero, add_zero, sub_zero]
  exact Finset.sum_congr rfl fun e _ => by rw [Compensated.clamp_of_abs_le (hjump e)]

/-- The holding rate times the mean squared clamped jump is the carré du champ. -/
theorem holdRate_mul_integral_clamp_sq (rate : E → S → ℝ) (succ : E → S → S)
    (h_nn : ∀ e x, 0 ≤ rate e x) (f : S → ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (y : S)
    (hjump : ∀ e, |f (succ e y) - f y| ≤ κ) :
    EventJumpHold.holdRate rate y *
      ∫ e, (Compensated.clamp κ (f (e.1 y) - f y)) ^ 2
        ∂JumpHold.stepMeasure (EventJumpHold.jumpPMF rate succ h_nn) =
      ∑ e, rate e y * (f (succ e y) - f y) ^ 2 := by
  rw [holdRate_mul_integral rate succ h_nn y (fun z => (Compensated.clamp κ (f z - f y)) ^ 2)]
  simp only [sub_self, Compensated.clamp_of_abs_le (show |(0 : ℝ)| ≤ κ by simpa using hκ),
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, sub_zero]
  exact Finset.sum_congr rfl fun e _ => by rw [Compensated.clamp_of_abs_le (hjump e)]

/-- **Variance bound for the compensated test.** -/
theorem holdRate_mul_integral_test_sq_le (rate : E → S → ℝ) (succ : E → S → S)
    (h_nn : ∀ e x, 0 ≤ rate e x) (f : S → ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (U : Set S) (y : S)
    (hjump : ∀ e, |f (succ e y) - f y| ≤ κ) :
    EventJumpHold.holdRate rate y *
      ∫ e, (Compensated.test (EventJumpHold.jumpPMF rate succ h_nn) f κ U y e) ^ 2
        ∂JumpHold.stepMeasure (EventJumpHold.jumpPMF rate succ h_nn) ≤
      2 * ∑ e, rate e y * (f (succ e y) - f y) ^ 2 +
        4 * (∑ e, rate e y * (f (succ e y) - f y)) ^ 2 / EventJumpHold.holdRate rate y := by
  have hq := EventJumpHold.holdRate_pos rate h_nn y
  have h1 := Compensated.integral_test_sq_le (P := EventJumpHold.jumpPMF rate succ h_nn)
    (f := f) (U := U) hκ y
  rw [← holdRate_mul_integral_clamp_sq rate succ h_nn f hκ y hjump,
    ← holdRate_mul_drift rate succ h_nn f hκ y hjump]
  calc EventJumpHold.holdRate rate y * ∫ e, (Compensated.test
        (EventJumpHold.jumpPMF rate succ h_nn) f κ U y e) ^ 2
          ∂JumpHold.stepMeasure (EventJumpHold.jumpPMF rate succ h_nn)
      ≤ EventJumpHold.holdRate rate y * (2 * ∫ e, (Compensated.clamp κ (f (e.1 y) - f y)) ^ 2
          ∂JumpHold.stepMeasure (EventJumpHold.jumpPMF rate succ h_nn) +
          4 * (Compensated.drift (EventJumpHold.jumpPMF rate succ h_nn) f κ y) ^ 2) :=
        mul_le_mul_of_nonneg_left h1 hq.le
    _ = _ := by field_simp

end Generator

end WantedExt.Biology.HamiltonJacobiLimitWanted
