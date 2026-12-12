/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.ExponentialDerivativeSamples
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # A linear primitive versus an exponential primitive -/

-- A nonzero constant derivative cannot be confused with a nonconstant exponential
-- by sampling the two primitives at three distinct points, even with an unknown offset.
example (t : Fin 3 → ℝ) (ht : Function.Injective t) (c : ℝ) :
    ¬ ∀ i, t i + c = Real.exp (t i) := by
  intro h
  have hf (x : ℝ) : HasDerivAt (fun y : ℝ => y + c) (1 * Real.exp (0 * x)) x := by
    simpa using (hasDerivAt_id x).add_const c
  have hg (x : ℝ) : HasDerivAt Real.exp (1 * Real.exp (1 * x)) x := by
    simpa using Real.hasDerivAt_exp x
  exact zero_ne_one (Real.exp_derivative_parameters_eq_of_three_values one_ne_zero hf hg ht h).2
