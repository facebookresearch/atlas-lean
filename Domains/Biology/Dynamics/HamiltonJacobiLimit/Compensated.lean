/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.StepMartingale
public import Domains.Biology.Dynamics.HamiltonJacobiLimit.TimeBound
public import Domains.Biology.Dynamics.StochasticCRNNonExplosion
public import MathlibExt.Probability.Distributions.ExponentialMoments

/-!
# The compensated increments of an observable of the jump–hold chain

Draft. For an observable `f` whose jumps from the states of a set `U` are at most `κ`, the
increment test `φ(y, e) = 1_U(y) (clamp(f(e.1 y) - f y) - e.2 D(y))`, with `D(y)` the mean
clamped jump, is centered under the step law, dominated by `κ (1 + |e.2|)`, and almost surely
equal along the chain to `f(Y (j+1)) - f(Y j) - E j D(Y j)`.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open scoped ENNReal

namespace Compensated

variable {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]

/-- Clamping to `[-κ, κ]`. -/
def clamp (κ a : ℝ) : ℝ := max (-κ) (min a κ)

theorem abs_clamp_le {κ : ℝ} (hκ : 0 ≤ κ) (a : ℝ) : |clamp κ a| ≤ κ := by
  unfold clamp; rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_right _ _)

theorem clamp_of_abs_le {κ a : ℝ} (h : |a| ≤ κ) : clamp κ a = a := by
  unfold clamp
  rw [min_eq_left (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

variable (P : S → PMF S) (f : S → ℝ) (κ : ℝ) (U : Set S)

/-- The mean clamped jump of `f` from `y`. -/
noncomputable def drift (y : S) : ℝ :=
  ∫ e, clamp κ (f (e.1 y) - f y) ∂JumpHold.stepMeasure P

/-- The compensated increment test. -/
noncomputable def test (y : S) (e : (S → S) × ℝ) : ℝ :=
  U.indicator (fun y => clamp κ (f (e.1 y) - f y) - e.2 * drift P f κ y) y

variable {P f κ U}

omit [Countable S] [MeasurableSingletonClass S] in
theorem abs_drift_le (hκ : 0 ≤ κ) (y : S) : |drift P f κ y| ≤ κ := by
  unfold drift
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ e, |clamp κ (f (e.1 y) - f y)| ∂JumpHold.stepMeasure P ≤ ∫ _e, κ ∂JumpHold.stepMeasure P :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          (integrable_const _) (Eventually.of_forall fun e => abs_clamp_le hκ _)
    _ = κ := by simp

theorem measurable_clampJump (y : S) :
    Measurable fun e : (S → S) × ℝ => clamp κ (f (e.1 y) - f y) := by
  unfold clamp
  have : Measurable fun e : (S → S) × ℝ => f (e.1 y) :=
    (measurable_of_countable f).comp ((measurable_pi_apply y).comp measurable_fst)
  fun_prop

theorem measurable_test (y : S) : Measurable (test P f κ U y) := by
  unfold test
  by_cases hy : y ∈ U
  · simp only [indicator_of_mem hy]
    exact (measurable_clampJump y).sub (measurable_snd.mul_const _)
  · simp only [indicator_of_notMem hy]
    exact measurable_const

omit [Countable S] [MeasurableSingletonClass S] in
theorem abs_test_le (hκ : 0 ≤ κ) (y : S) (e : (S → S) × ℝ) :
    |test P f κ U y e| ≤ κ + κ * |e.2| := by
  unfold test
  by_cases hy : y ∈ U
  · simp only [indicator_of_mem hy]
    refine (abs_sub _ _).trans (add_le_add (abs_clamp_le hκ _) ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_drift_le hκ y) (abs_nonneg _)
  · simp only [indicator_of_notMem hy, abs_zero]
    positivity

omit [Countable S] [MeasurableSingletonClass S] in
theorem map_snd_stepMeasure :
    (JumpHold.stepMeasure P).map Prod.snd = expMeasure 1 := JumpHold.stepMeasure_map_snd P

omit [Countable S] [MeasurableSingletonClass S] in
theorem integrable_snd_stepMeasure :
    Integrable (fun e : (S → S) × ℝ => e.2) (JumpHold.stepMeasure P) := by
  have h := integrable_id_expMeasure (r := 1) one_pos
  rw [← map_snd_stepMeasure (P := P)] at h
  exact (integrable_map_measure h.1 measurable_snd.aemeasurable).1 h

omit [Countable S] [MeasurableSingletonClass S] in
theorem integral_snd_stepMeasure :
    ∫ e : (S → S) × ℝ, e.2 ∂JumpHold.stepMeasure P = 1 := by
  have h := integral_map (φ := Prod.snd) (f := fun x : ℝ => x) (μ := JumpHold.stepMeasure P)
    measurable_snd.aemeasurable aestronglyMeasurable_id
  rw [map_snd_stepMeasure] at h
  rw [← h]
  simpa using integral_id_expMeasure (r := 1) one_pos

omit [Countable S] [MeasurableSingletonClass S] in
theorem memLp_snd_stepMeasure :
    MemLp (fun e : (S → S) × ℝ => e.2) 2 (JumpHold.stepMeasure P) := by
  have hi : Integrable (fun x : ℝ => x ^ 2) (expMeasure 1) := integrable_pow_expMeasure one_pos 2
  have h2 : MemLp (id : ℝ → ℝ) 2 (expMeasure 1) := by
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
    simpa using hi
  rw [← map_snd_stepMeasure (P := P)] at h2
  exact (memLp_map_measure_iff h2.aestronglyMeasurable measurable_snd.aemeasurable).1 h2

omit [Countable S] [MeasurableSingletonClass S] in
theorem memLp_weight :
    MemLp (fun e : (S → S) × ℝ => κ + κ * |e.2|) 2 (JumpHold.stepMeasure P) :=
  (memLp_const κ).add ((memLp_snd_stepMeasure (P := P)).norm.const_mul κ |>.congr_norm
    (by fun_prop) (Eventually.of_forall fun e => by simp [Real.norm_eq_abs]))

theorem integral_test (hκ : 0 ≤ κ) (y : S) :
    ∫ e, test P f κ U y e ∂JumpHold.stepMeasure P = 0 := by
  unfold test
  by_cases hy : y ∈ U
  · simp only [indicator_of_mem hy]
    have hc : Integrable (fun e : (S → S) × ℝ => clamp κ (f (e.1 y) - f y))
        (JumpHold.stepMeasure P) := by
      refine (integrable_const κ).mono' (measurable_clampJump y).aestronglyMeasurable
        (Eventually.of_forall fun e => ?_)
      rw [Real.norm_eq_abs]
      exact abs_clamp_le hκ _
    rw [integral_sub hc ((integrable_snd_stepMeasure (P := P)).mul_const _), integral_mul_const,
      integral_snd_stepMeasure, one_mul]
    simp [drift]
  · simp [indicator_of_notMem hy]

end Compensated

end WantedExt.Biology.HamiltonJacobiLimitWanted
