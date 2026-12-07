/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.CompactFellerStochasticContinuity
import Mathlib.Topology.UnitInterval
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Tests for uniform small-time kernel tails

A family on the unit interval retains the starting point with weight `1 / (1 + t)`
and jumps to zero with weight `t / (1 + t)`. The tests cover positive-time tails,
the inclusive distance boundary, and time zero.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal unitInterval
open MathlibExt.Probability.PositiveOperatorKernel
open MathlibExt.Probability.CompactFellerStochasticContinuity

namespace MathlibExtTest.Probability.CompactFellerStochasticContinuity

private noncomputable def relaxation (t : ℝ≥0) : C(I, ℝ) →P[ℝ] C(I, ℝ) :=
  let A : C(I, ℝ) →L[ℝ] C(I, ℝ) :=
    (1 / (1 + (t : ℝ))) • ContinuousLinearMap.id ℝ C(I, ℝ) +
      ((t : ℝ) / (1 + (t : ℝ))) •
        (ContinuousLinearMap.const ℝ I).comp (ContinuousMap.evalCLM ℝ (0 : I))
  PositiveContinuousLinearMap.mk
    (PositiveLinearMap.mk A.toLinearMap fun f g hfg => by
      apply ContinuousMap.le_def.mpr
      intro x
      change 1 / (1 + (t : ℝ)) * f x + (t : ℝ) / (1 + (t : ℝ)) * f 0 ≤
        1 / (1 + (t : ℝ)) * g x + (t : ℝ) / (1 + (t : ℝ)) * g 0
      exact add_le_add
        (mul_le_mul_of_nonneg_left (ContinuousMap.le_def.mp hfg x) (by positivity))
        (mul_le_mul_of_nonneg_left (ContinuousMap.le_def.mp hfg 0) (by positivity)))
    A.continuous

private theorem relaxation_apply (t : ℝ≥0) (f : C(I, ℝ)) :
    relaxation t f = (1 / (1 + (t : ℝ))) • f +
      ((t : ℝ) / (1 + (t : ℝ))) • ContinuousMap.const I (f 0) := rfl

private theorem relaxation_unital (t : ℝ≥0) : relaxation t 1 = 1 := by
  ext x
  change 1 / (1 + (t : ℝ)) * 1 + (t : ℝ) / (1 + (t : ℝ)) * 1 = 1
  have ht : 1 + (t : ℝ) ≠ 0 := by positivity
  field_simp

private theorem relaxation_strong (f : C(I, ℝ)) :
    Tendsto (fun t => relaxation t f) (𝓝 0) (𝓝 f) := by
  have hcont : Continuous (fun t : ℝ≥0 =>
      (1 / (1 + (t : ℝ))) • f +
        ((t : ℝ) / (1 + (t : ℝ))) • ContinuousMap.const I (f 0)) := by
    fun_prop (disch := intro t; positivity)
  simpa [relaxation_apply] using hcont.continuousAt.tendsto (x := 0)

private theorem relaxation_kernel (t : ℝ≥0) (x : I) :
    markovKernelOfPositiveOperator (relaxation t) (relaxation_unital t) x =
      Real.toNNReal (1 / (1 + (t : ℝ))) • Measure.dirac x +
        Real.toNNReal ((t : ℝ) / (1 + (t : ℝ))) • Measure.dirac (0 : I) := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  change (∫ y, f.toContinuousMap y ∂markovKernelOfPositiveOperator (relaxation t)
    (relaxation_unital t) x) = ∫ y, f.toContinuousMap y
      ∂(Real.toNNReal (1 / (1 + (t : ℝ))) • Measure.dirac x +
        Real.toNNReal ((t : ℝ) / (1 + (t : ℝ))) • Measure.dirac (0 : I))
  rw [integral_markovKernelOfPositiveOperator]
  rw [integral_add_measure
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)]
  have h₁ : 0 ≤ 1 / (1 + (t : ℝ)) := by positivity
  have h₂ : 0 ≤ (t : ℝ) / (1 + (t : ℝ)) := by positivity
  simp only [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def,
    Real.coe_toNNReal _ h₁, Real.coe_toNNReal _ h₂, smul_eq_mul]
  rfl

private theorem unit_tail : {y : I | 1 ≤ dist (1 : I) y} = {0} := by
  ext y
  change (1 ≤ dist (1 : I) y) ↔ y = 0
  rw [Subtype.dist_eq, Real.dist_eq]
  change (1 ≤ |1 - (y : ℝ)|) ↔ y = 0
  rw [abs_of_nonneg (sub_nonneg.mpr y.property.2)]
  constructor
  · intro hy
    apply Subtype.ext
    change (y : ℝ) = 0
    linarith [y.property.1]
  · intro hy
    subst y
    norm_num

private theorem relaxation_tail (t : ℝ≥0) :
    (markovKernelOfPositiveOperator (relaxation t) (relaxation_unital t) (1 : I))
      {y | 1 ≤ dist (1 : I) y} = ENNReal.ofReal ((t : ℝ) / (1 + (t : ℝ))) := by
  rw [unit_tail, relaxation_kernel]
  simp [ENNReal.ofReal]

example (t : ℝ≥0) (ht : 0 < t) :
    0 < (markovKernelOfPositiveOperator (relaxation t) (relaxation_unital t) (1 : I))
      {y | 1 ≤ dist (1 : I) y} := by
  rw [relaxation_tail, ENNReal.ofReal_pos]
  exact div_pos ht (by positivity)

example :
    (markovKernelOfPositiveOperator (relaxation 0) (relaxation_unital 0) (1 : I))
      {y | 1 ≤ dist (1 : I) y} = 0 := by
  simp [relaxation_tail]

example {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ≥0, (t : ℝ) < δ →
      ENNReal.ofReal ((t : ℝ) / (1 + (t : ℝ))) ≤ ENNReal.ofReal η := by
  obtain ⟨δ, hδ, htail⟩ := uniform_small_time_tail relaxation relaxation_unital
    relaxation_strong (ε := 1) (by norm_num) hη
  refine ⟨δ, hδ, fun t ht => ?_⟩
  simpa only [relaxation_tail] using htail t ht (1 : I)

example {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ≥0, 0 < t → (t : ℝ) < δ → ∀ x : I,
      (markovKernelOfPositiveOperator (relaxation t) (relaxation_unital t) x)
        {y | ε ≤ dist x y} ≤ ENNReal.ofReal η := by
  obtain ⟨δ, hδ, htail⟩ :=
    uniform_small_time_tail relaxation relaxation_unital relaxation_strong hε hη
  exact ⟨δ, hδ, fun t _ ht x => htail t ht x⟩

example : relaxation 0 = PositiveContinuousLinearMap.id ℝ C(I, ℝ) := by
  ext f x
  simp [relaxation_apply]

example : relaxation (1 : ℝ≥0) ≠ PositiveContinuousLinearMap.id ℝ C(I, ℝ) := by
  intro h
  let f : C(I, ℝ) := ⟨fun x => (x : ℝ), continuous_subtype_val⟩
  have h' := congrArg (fun A : C(I, ℝ) →P[ℝ] C(I, ℝ) => A f 1) h
  norm_num [relaxation_apply, f] at h'

end MathlibExtTest.Probability.CompactFellerStochasticContinuity
