/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.OperatorTheory.PositiveKernelProducts
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! # Kernel evaluation on an atomic habitat and product order -/

@[expose] public section

open MeasureTheory ContinuousKernel

example {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSingletonClass X] (y x : X) (K : C(X × X, ℝ)) (u : C(X, ℝ)) :
    integralOperator (Measure.dirac y) K u x = K (x, y) * u y := by
  rw [integralOperator_apply, integral_dirac]

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℕ → E →L[ℝ] E) (x : E) :
    forwardProduct T 2 x = T 1 (T 0 x) := rfl
