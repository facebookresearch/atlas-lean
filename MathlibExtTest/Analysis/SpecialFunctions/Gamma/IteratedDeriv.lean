/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Gamma.IteratedDeriv

/-!
# The derivatives of the Gamma function as integrals: API checks
-/

@[expose] public section

open MeasureTheory Set

#check @Complex.iteratedDeriv_Gamma
#check @Complex.iteratedDeriv_Gamma_one

/-- `Γ(1) = ∫ e^{-t} = 1`, the case `k = 0`. -/
example : ((∫ t in Ioi (0 : ℝ), Real.log t ^ 0 * Real.exp (-t) : ℝ) : ℂ) = 1 := by
  rw [← Complex.iteratedDeriv_Gamma_one 0, iteratedDeriv_zero, Complex.Gamma_one]
