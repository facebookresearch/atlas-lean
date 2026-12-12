/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.PeriodicWirtinger
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Real

-- The fundamental Fourier mode attains the sharp constant at period 2π.
example : (∫ t in 0..2 * π, sin t ^ 2) = ∫ t in 0..2 * π, cos t ^ 2 := by
  have hp : 0 < 2 * π := by positivity
  have hm : (∫ t in 0..2 * π, sin t) = 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * π)
      (f := fun t => -cos t) (f' := sin) (fun t _ => by
        simpa only [Pi.neg_def, neg_neg] using (hasDerivAt_cos t).neg)
      (continuous_sin.intervalIntegrable _ _)
    simpa using h
  apply le_antisymm
  · simpa [hp.ne'] using Function.Periodic.wirtinger_sq hp sin_periodic hasDerivAt_sin
      continuous_cos hm
  · have hm' : (∫ t in 0..2 * π, cos t) = 0 := by
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * π)
        (fun t _ => hasDerivAt_sin t) (continuous_cos.intervalIntegrable _ _)
    simpa [hp.ne'] using Function.Periodic.wirtinger_sq hp cos_periodic hasDerivAt_cos
      continuous_sin.neg hm'
