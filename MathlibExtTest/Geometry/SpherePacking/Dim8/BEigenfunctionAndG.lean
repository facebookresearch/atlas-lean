/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim8.b.Eigenfunction
import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim8.g.Cancellation
import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim8.g.IntegralLemmas

/-! Tests for the Fourier transform of `b` and the integral representations of the magic function
`g` in dimension 8. -/

open MathlibExt.Geometry.SpherePacking MathlibExt.Geometry.SpherePacking.MagicFunction
open MeasureTheory

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)

-- `Ψ₁' r z = ψT'(z) e^{π i r z}`.
example (r : ℝ) (z : ℂ) :
    b.Fourier.Ψ₁' r z = b.ψT' z * Complex.exp ((Real.pi : ℂ) * Complex.I * (r : ℂ) * z) :=
  rfl

-- The Fourier transform sends `J₅` to `-J₆`.
example : FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ) b.SchwartzIntegrals.J₅ =
    -b.SchwartzIntegrals.J₆ :=
  b.Fourier.perm_J₅

-- `bAnotherBase t = ψI'(it) - 144 - e^{2πt}`.
example (t : ℝ) :
    g.CohnElkies.IntegralReps.bAnotherBase t =
      b.ψI' (Complex.I * (t : ℂ)) - (144 : ℂ) - (Real.exp (2 * Real.pi * t) : ℂ) :=
  rfl

-- `∫₀^∞ e^{-π t} dt = 1 / π` (the case `u = 1`).
example : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-Real.pi * 1 * t)) = 1 / (Real.pi * 1) :=
  g.CohnElkies.integral_exp_neg_pi_mul_Ioi one_pos

-- `ACDomain` is the right half-plane with the point `2` removed.
example : g.CohnElkies.IntegralReps.ACDomain = Complex.rightHalfPlane \ {2} :=
  rfl

-- `zI t ht` is the point `i t`.
example (t : ℝ) (ht : 0 < t) :
    ((g.CohnElkies.IntegralReps.zI t ht : UpperHalfPlane) : ℂ) = Complex.I * (t : ℂ) :=
  rfl
