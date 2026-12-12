/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim8.b.PsiBounds
import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim8.b.Schwartz

/-! Tests for the functions `ψI`, `ψT`, `ψS` and the integrals defining the `-1` Fourier
eigenfunction `b` in dimension 8. -/

open MathlibExt.Geometry.SpherePacking.MagicFunction
open MathlibExt.Geometry.SpherePacking.MagicFunction.b
open MathlibExt.Geometry.SpherePacking.MagicFunction.Parametrisations
open Complex Set

-- `ψI'` is `ψI` on the upper half-plane, extended by `0`.
example (z : ℂ) : ψI' z = if hz : 0 < z.im then ψI ⟨z, hz⟩ else 0 :=
  rfl

-- `J₅'` unfolds to `-2` times the interval integral along `z₅'`.
example (x : ℝ) :
    RealIntegrals.J₅' x =
      -2 * ∫ t in (0 : ℝ)..1, I * ψI' (z₅' t) * cexp (Real.pi * I * x * (z₅' t)) :=
  rfl

-- `ψI = ψT + ψS`.
example : ψI = ψT + ψS :=
  ψI_eq_add_ψT_ψS

-- Along the contour pieces `z₁'` and `z₅'`, `ψT'` and `ψI'` agree on `[0, 1]`.
example (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ψT' (z₁' t) = ψI' (z₅' t) :=
  PsiParamRelations.ψT'_z₁'_eq_ψI'_z₅' t ht

-- `ψS` decays like `exp (-π t)` on the imaginary axis for `t ≥ 1`.
example : ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
    ‖ψS.resToImagAxis t‖ ≤ C * Real.exp (-Real.pi * t) :=
  PsiBounds.PsiExpBounds.exists_bound_norm_ψS_resToImagAxis_exp_Ici_one

-- On `[0, ∞)` the cut-off Schwartz function `J₁'` equals the integral `J₁'`.
example (r : ℝ) (hr : 0 ≤ r) :
    (SchwartzIntegrals.J₁' : ℝ → ℂ) r = RealIntegrals.J₁' r :=
  SchwartzIntegrals.J₁'_apply_of_nonneg r hr
