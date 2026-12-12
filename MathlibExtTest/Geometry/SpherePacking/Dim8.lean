/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePacking.Dim8.MainTheorem
import MathlibExt.Geometry.SpherePacking.Dim8.UpperBound
import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim8.a.Eigenfunction
import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim8.a.SpecialValues
import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim8.b.Eigenfunction
import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim8.b.Schwartz
import MathlibExt.Geometry.SpherePacking.MagicFunction.WedgeSetContour
import MathlibExt.Geometry.SpherePacking.ModularForms.Dim8.Inequalities

open MathlibExt.Geometry.SpherePacking MathlibExt.Geometry.SpherePacking.MagicFunction
open scoped FourierTransform

local notation "ℝ⁸" => EuclideanSpace ℝ (Fin 8)

-- The `E₈` lattice packing is optimal: the sphere packing density of `ℝ⁸` is `π⁴/384`.
example : MathlibExt.Geometry.euclideanPackingDensity 8 = ENNReal.ofReal (Real.pi ^ 4 / 384) :=
  euclideanPackingDensity_eight

example : MathlibExt.Geometry.KeplerPackingComparison.Δ 8 = Real.pi ^ 4 / 384 :=
  optimalDensity_eight

-- `t ↦ F(it) / G(it)` decreases on `(0, ∞)` from the limit `18 / π²` at `0⁺`.
example : StrictAntiOn Dim8.FmodGReal (Set.Ioi 0) :=
  Dim8.FmodG_strictAntiOn

example : Filter.Tendsto Dim8.FmodGReal (nhdsWithin 0 (Set.Ioi 0))
    (nhds (18 * Real.pi ^ (-2 : ℤ))) :=
  Dim8.tendsto_FmodGReal_nhdsGT_zero

example {t : ℝ} (ht : 0 < t) :
    Dim8.FReal t - 18 * Real.pi ^ (-2 : ℤ) * Dim8.GReal t < 0 :=
  Dim8.FReal_sub_mul_GReal_neg ht

example {t : ℝ} (ht : 0 < t) :
    Dim8.FReal t + 18 * Real.pi ^ (-2 : ℤ) * Dim8.GReal t > 0 :=
  Dim8.FReal_add_mul_GReal_pos ht

-- `a` and `b` are `±1` eigenfunctions of the Fourier transform with the stated values at `0`.
example : FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ) FourierEigenfunctions.a =
    FourierEigenfunctions.a :=
  a.Fourier.eig_a

example : FourierTransform.fourierCLE ℂ (SchwartzMap ℝ⁸ ℂ) FourierEigenfunctions.b =
    -FourierEigenfunctions.b :=
  b.Fourier.eig_b

example : FourierEigenfunctions.a (0 : ℝ⁸) = -8640 * Complex.I / Real.pi :=
  a.SpecialValues.a_zero

-- The Cohn-Elkies sign conditions for `g`.
example (x : ℝ⁸) (hx : 2 ≤ ‖x‖ ^ 2) : (g x).re ≤ 0 :=
  g.CohnElkies.g_nonpos_of_norm_sq_ge_two x hx

example (x : ℝ⁸) : (𝓕 g x).re ≥ 0 :=
  g.CohnElkies.fourier_g_nonneg x

-- A function holomorphic on the upper half-plane gives a closed one-form on `wedgeSet`.
example : Contour.ClosedOneFormOn (scalarOneForm id) wedgeSet :=
  Contour.closedOneFormOn_scalarOneForm_wedgeSet differentiableOn_id continuousWithinAt_id
