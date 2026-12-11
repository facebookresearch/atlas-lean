/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.ExactBooleanLearning
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for exact Boolean learning

A complete two-dimensional sample recovers a coordinate function, with zero coefficients
on the other coordinate and the higher-degree character. A second degree bound exceeds
the dimension. The probability corollaries specialize the sample bounds.

## Main results

* `CSLibExtTest.TheoryOfComputation.ExactBooleanLearning.complete_sample_recovers_coordinate`
  exhibits a correctly labelled two-dimensional sample that recovers a coordinate function.

## References

Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014,
§3.4, Theorem 3.36 and Exercises 1.11(b), 3.36, for exact learning and coefficient rounding.
The explicit sample and ceiling bounds are the quantitative formulation here, not bounds
stated in Theorem 3.36.
-/

public section

namespace CSLibExtTest.TheoryOfComputation.ExactBooleanLearning

open BooleanCube MeasureTheory
open Cslib.MachineLearning.PACLearning
open Cslib.MachineLearning.ExactBooleanLearningWanted
open scoped BigOperators NNReal ENNReal

private def inputs : Fin 4 → BoolCube 2 :=
  ![![false, false], ![false, true], ![true, false], ![true, true]]

private def target (x : BoolCube 2) : Bool := x 0

private def data : LabeledSample (BoolCube 2) Bool 4 := fun j => (inputs j, target (inputs j))

example : empiricalCoeff 2 4 data ∅ = 0 := by
  norm_num [empiricalCoeff, data, inputs, target, Fin.sum_univ_four, cubeVal]

example : empiricalCoeff 2 4 data {0} = 1 := by
  norm_num [empiricalCoeff, data, inputs, target, Fin.sum_univ_four, cubeVal]

example : empiricalCoeff 2 4 data {1} = 0 := by
  norm_num [empiricalCoeff, data, inputs, target, Fin.sum_univ_four, cubeVal]

example : roundedCoeff 2 1 4 data {0, 1} = 0 := by
  norm_num [roundedCoeff]

example : roundedCoeff 2 3 4 data {0} = 1 := by
  norm_num [roundedCoeff, empiricalCoeff, data, inputs, target, Fin.sum_univ_four, cubeVal]

private theorem indices : lowDegreeIndices 2 1 = {∅, {0}, {1}} := by
  decide

private theorem recovers : reconstruction 2 1 4 data = cubeVal ∘ target := by
  funext x
  rw [reconstruction, indices]
  norm_num [roundedCoeff, empiricalCoeff, data, inputs, target, Fin.sum_univ_four, cubeVal]

theorem complete_sample_recovers_coordinate :
    ∃ d : LabeledSample (BoolCube 2) Bool 4, (∀ j, (d j).2 = (d j).1 0) ∧
      fourierLearner 2 1 4 d = fun x => x 0 := by
  refine ⟨data, fun _ => rfl, ?_⟩
  change fourierLearner 2 1 4 data = target
  funext x
  simp only [fourierLearner, recovers, Function.comp_apply, target]
  cases x 0 <;> norm_num [cubeVal]

example (m : ℕ) (hm : 8 * Real.log 12 ≤ (m : ℝ)) :
    LearnsUniformExamples (fourierLearner 2 1 m)
      {f | MultilinearDegreeLE 2 (cubeVal ∘ f) 1} 0 (1 / 2) := by
  have h := exact_learning_of_fourier_degree_le 2 1 (by omega) (1 / 2)
    (by norm_num) (by norm_num)
  apply (h.2.1 m ?_).2
  convert hm using 1; norm_num [indices]

example : ∃ m : ℕ, LearnsUniformExamples (fourierLearner 2 3 m)
    {f : BoolCube 2 → Bool | MultilinearDegreeLE 2 (cubeVal ∘ f) 3} 0 (1 / 2) := by
  obtain ⟨m, _, _, hm⟩ :=
    (exact_learning_of_fourier_degree_le 2 3 (by omega) (1 / 2)
      (by norm_num) (by norm_num)).2.2
  exact ⟨m, hm⟩

end CSLibExtTest.TheoryOfComputation.ExactBooleanLearning
