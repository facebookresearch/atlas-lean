/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.MeasureTheory.VectorMeasure.ComplexConjugateIntegral
public import MathlibExt.MeasureTheory.VectorMeasure.ComplexIntegral
public import MathlibExt.MeasureTheory.Integral.RieszMarkovKakutani.Complex
public import MathlibExt.MeasureTheory.Function.BoundedMeasurable.Continuous
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Tactic.NormNum

/-!
# Complex conjugation on atomic, infinite-support and empty measures

Two nonreal atoms test bounded integration and the regular continuous pairing.
A geometric complex measure has nonzero mass at every natural number. The
empty-space case keeps the zero measure and the pointwise zero function norm.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open MathlibExt.MeasureTheory MathlibExt.MeasureTheory.Function
open MathlibExt.MeasureTheory.VectorMeasure

namespace MathlibExtTest.ComplexConjugateIntegral

private def atomicMeasure : ComplexMeasure Bool :=
  VectorMeasure.dirac false (1 + 2 * Complex.I) +
    VectorMeasure.dirac true (-3 + Complex.I)

private def atomicFunction : C(Bool, ℂ) where
  toFun b := if b = true then -1 + 4 * Complex.I else 2 - Complex.I
  continuous_toFun := continuous_of_discreteTopology

private def atomicRegular : RegularComplexMeasure Bool :=
  ⟨atomicMeasure, by
    change atomicMeasure.variation.Regular
    letI : IsFiniteMeasure atomicMeasure.variation :=
      ComplexMeasure.isFiniteMeasure_variation atomicMeasure
    infer_instance⟩

private theorem atomicIntegral (f : BoundedMeasurableFunction Bool) :
    complexIntegral atomicMeasure f =
      f false * (1 + 2 * Complex.I) + f true * (-3 + Complex.I) := by
  change complexIntegral
    (VectorMeasure.dirac false (1 + 2 * Complex.I) +
      VectorMeasure.dirac true (-3 + Complex.I)) f = _
  rw [complexIntegral_add_measure]
  change (∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ;
      VectorMeasure.dirac false (1 + 2 * Complex.I)]) +
    (∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ;
      VectorMeasure.dirac true (-3 + Complex.I)]) = _
  rw [VectorMeasure.integral_dirac, VectorMeasure.integral_dirac]
  rfl

example :
    conjugateComplexMeasure (conjugateComplexMeasure atomicMeasure) = atomicMeasure ∧
    (conjugateComplexMeasure atomicMeasure).variation = atomicMeasure.variation ∧
    complexIntegral atomicMeasure
      (BoundedMeasurableFunction.ofContinuousMap atomicFunction) = 3 - 10 * Complex.I ∧
    complexIntegralDual (conjugateRegularComplexMeasure atomicRegular) atomicFunction =
      7 - 16 * Complex.I ∧
    (conjugateRegularComplexMeasure atomicRegular : ComplexMeasure Bool) {false} =
      1 - 2 * Complex.I := by
  refine ⟨conjugateComplexMeasure_twice _, conjugateComplexMeasure_variation _, ?_, ?_, ?_⟩
  · rw [atomicIntegral]
    apply Complex.ext <;>
      norm_num [BoundedMeasurableFunction.ofContinuousMap_apply, atomicFunction]
  · rw [complexIntegralDual_conjugateRegularComplexMeasure, complexIntegralDual_apply]
    change star (complexIntegral atomicMeasure
      (BoundedMeasurableFunction.ofContinuousMap (star atomicFunction))) = _
    rw [atomicIntegral]
    have hfalse :
        BoundedMeasurableFunction.ofContinuousMap (star atomicFunction) false =
          2 + Complex.I := by
      change star (2 - Complex.I) = 2 + Complex.I
      apply Complex.ext <;> norm_num [Complex.star_def]
    have htrue :
        BoundedMeasurableFunction.ofContinuousMap (star atomicFunction) true =
          -1 - 4 * Complex.I := by
      change star (-1 + 4 * Complex.I) = -1 - 4 * Complex.I
      apply Complex.ext <;> norm_num [Complex.star_def]
    rw [hfalse, htrue]
    apply Complex.ext <;> norm_num [Complex.star_def]
  · rw [conjugateRegularComplexMeasure_coe, conjugateComplexMeasure_apply]
    change star (VectorMeasure.dirac false (1 + 2 * Complex.I) {false} +
      VectorMeasure.dirac true (-3 + Complex.I) {false}) = _
    apply Complex.ext <;> norm_num [VectorMeasure.dirac, Complex.star_def]

private def halfProbability : unitInterval :=
  ⟨(1 / 2 : ℝ), by constructor <;> norm_num⟩

private theorem halfProbability_ne_zero : halfProbability ≠ 0 := by
  intro h
  have hreal := congrArg Subtype.val h
  norm_num [halfProbability] at hreal

private theorem halfProbability_ne_one : halfProbability ≠ 1 := by
  intro h
  have hreal := congrArg Subtype.val h
  norm_num [halfProbability] at hreal

private abbrev geometricBase : Measure ℕ :=
  ProbabilityTheory.geometricMeasure halfProbability

private def geometricComplex : ComplexMeasure ℕ :=
  geometricBase.toSignedMeasure.toComplexMeasure geometricBase.toSignedMeasure

private theorem geometricComplex_re_singleton (n : ℕ) :
    (geometricComplex {n}).re = geometricBase.real {n} := by
  change geometricBase.toSignedMeasure {n} = geometricBase.real {n}
  exact Measure.toSignedMeasure_apply_measurable (measurableSet_singleton n)

private theorem geometricComplex_univ : geometricComplex univ = 1 + Complex.I := by
  change (⟨geometricBase.toSignedMeasure univ,
    geometricBase.toSignedMeasure univ⟩ : ℂ) = 1 + Complex.I
  apply Complex.ext <;> simp [Measure.toSignedMeasure_apply, measureReal_def]

private theorem geometricIntegral_one :
    complexIntegral geometricComplex (1 : BoundedMeasurableFunction ℕ) =
      1 + Complex.I := by
  have h : BoundedMeasurableFunction.indicator univ MeasurableSet.univ =
      (1 : BoundedMeasurableFunction ℕ) := by
    ext n
    rw [BoundedMeasurableFunction.indicator_apply]
    simp
  rw [← h, complexIntegral_indicator, geometricComplex_univ]

example :
    (∀ n : ℕ, conjugateComplexMeasure geometricComplex {n} ≠ 0) ∧
    (conjugateComplexMeasure geometricComplex).variation = geometricComplex.variation ∧
    complexIntegral (conjugateComplexMeasure geometricComplex)
      (1 : BoundedMeasurableFunction ℕ) = 1 - Complex.I := by
  refine ⟨?_, conjugateComplexMeasure_variation _, ?_⟩
  · intro n h
    have hvalue : star (geometricComplex {n}) = 0 := by
      simpa only [conjugateComplexMeasure_apply] using h
    have hzero : geometricComplex {n} = 0 := by
      simpa only [star_star, star_zero] using
        congrArg (star : ℂ → ℂ) hvalue
    have hpos : 0 < (geometricComplex {n}).re := by
      rw [geometricComplex_re_singleton]
      exact ProbabilityTheory.geometricMeasure_real_singleton_pos
        halfProbability_ne_zero halfProbability_ne_one n
    have hreal := congrArg Complex.re hzero
    exact (ne_of_gt hpos) (by simpa using hreal)
  · rw [complexIntegral_conjugateComplexMeasure, star_one, geometricIntegral_one]
    apply Complex.ext <;> norm_num [Complex.star_def]

example :
    conjugateComplexMeasure (conjugateComplexMeasure (0 : ComplexMeasure Empty)) = 0 ∧
    (conjugateComplexMeasure (0 : ComplexMeasure Empty)).variation = 0 ∧
    complexIntegral (conjugateComplexMeasure (0 : ComplexMeasure Empty))
      (0 : BoundedMeasurableFunction Empty) = 0 ∧
    ‖(0 : BoundedMeasurableFunction Empty)‖ = 0 := by
  have hnorm : ‖(0 : BoundedMeasurableFunction Empty)‖ = 0 := by
    change ‖(0 : lp (fun _ : Empty => ℂ) (⊤ : ENNReal))‖ = 0
    rw [lp.norm_eq_ciSup]
    simp
  refine ⟨conjugateComplexMeasure_twice _, ?_, complexIntegral_zero _, hnorm⟩
  rw [conjugateComplexMeasure_variation, VectorMeasure.variation_zero]

end MathlibExtTest.ComplexConjugateIntegral
