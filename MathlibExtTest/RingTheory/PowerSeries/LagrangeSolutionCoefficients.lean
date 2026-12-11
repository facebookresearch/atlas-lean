/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.PowerSeries.LagrangeSolutionCoefficients

/-! # Checks on implicit coefficient extraction -/

@[expose] public section

open PowerSeries

-- The kernel 1/(1-X) gives unit feedback coefficients and Catalan inversion.
example : convolutionPowerCoeff (feedbackCoeff (fun n => if n = 0 then 1 else 0)
    (fun n => if n = 0 then (1 : ℕ) else 0)) 4 3 = 20 := by decide +kernel

-- The empty convolution is the unit series, not the constant sequence one.
example : convolutionPowerCoeff (fun _ => (7 : ℕ)) 0 2 = 0 := by decide
