/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FixedLengthBinaryBlockCode
import Mathlib.Probability.ProbabilityMassFunction.Monad

open InformationTheory FixedLengthBinaryBlockCode

-- With no bits every block encodes to the same word, and the decoder has one possible output.
private def noBits : FixedLengthBinaryBlockCode Bool 1 0 :=
  ⟨fun _ ↦ Fin.elim0, fun _ _ ↦ false⟩

example : noBits.errorProbability (PMF.pure (fun _ ↦ true)) = 1 := by
  classical
  rw [errorProbability, PMF.toOuterMeasure_pure_apply, ite_eq_left]
  exact fun h ↦ Bool.false_ne_true (congrFun h 0)

example : noBits.errorProbability (PMF.pure (fun _ ↦ false)) = 0 := by
  classical
  rw [errorProbability, PMF.toOuterMeasure_pure_apply, ite_eq_right]
  exact fun h ↦ h rfl

example (n : ℕ+) : bitBudget n 0 = 0 := by simp [bitBudget]
