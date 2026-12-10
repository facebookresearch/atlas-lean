/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Domains.Biology.Dynamics.DescribingFunctionError

/-!
# Total-variation error bound for describing function approximations

`fourierTail_error_bound` is proved in `Domains.Biology.Dynamics.DescribingFunctionError`,
where `partialFourierSum` and `meanSquareError` are defined.
-/

@[expose] public section

namespace WantedExt.Biology.DescribingFunctionErrorWanted

/-- **Describing function as the complex first-harmonic gain.**
Describing function `N = 2C₁ / (-jb)`: the complex gain of the first
harmonic `C₁` relative to the sinusoidal input of amplitude `b` (amplitude
ratio and phase shift of the fundamental). -/
noncomputable def describingFunction (C₁ : ℂ) (b : ℝ) : ℂ :=
  2 * C₁ / (-Complex.I * (b : ℂ))

end WantedExt.Biology.DescribingFunctionErrorWanted
