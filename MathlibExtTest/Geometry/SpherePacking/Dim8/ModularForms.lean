/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePacking.ModularForms.Dim8.Basic
import MathlibExt.Geometry.SpherePacking.ModularForms.Dim8.Positivity
import MathlibExt.Geometry.SpherePacking.ModularForms.Dim8.L10OverAsymptotics

/-! Tests for the functions `F`, `G`, `L₁₀` of the 8-dimensional modular-form inequalities. -/

open scoped Real Manifold Topology ArithmeticFunction.sigma ModularForm MatrixGroups Derivative
open Filter Complex UpperHalfPlane
open ModularForm
open MathlibExt.ThetaConstants MathlibExt.Discriminant MathlibExt.Quasimodular
  MathlibExt.SerreDerivative MathlibExt.ImaginaryAxis MathlibExt.QSeries
  MathlibExt.SlashGenerators
open MathlibExt.Geometry.SpherePacking.Dim8
open Derivative EisensteinSeries

-- `G` unfolds to `H₂³ (2 H₂² + 5 H₂ H₄ + 5 H₄²)`.
example : G = H₂ ^ 3 * (2 * H₂ ^ 2 + 5 * H₂ * H₄ + 5 * H₄ ^ 2) :=
  rfl

-- `FReal t` is the real part of `F (i t)` (via `resToImagAxis`).
example (t : ℝ) : FReal t = (F.resToImagAxis t).re :=
  rfl

-- `FmodGReal` is the quotient `FReal / GReal`, pointwise.
example (t : ℝ) : FmodGReal t = FReal t / GReal t :=
  rfl

-- For `t > 0`, `F (i t)` equals the real number `FReal t`.
example {t : ℝ} (ht : 0 < t) : F.resToImagAxis t = FReal t :=
  F_eq_FReal ht

-- `F` and `G` are real and positive on the imaginary axis.
example : ResToImagAxis.Pos F ∧ ResToImagAxis.Pos G :=
  ⟨F_pos, G_pos⟩

-- `L₁₀` is real on the imaginary axis and eventually positive there.
example : ResToImagAxis.EventuallyPos L₁₀ :=
  L₁₀_eventuallyPos
