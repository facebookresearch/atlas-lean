/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The reciprocal map from `ℂ` to the Riemann sphere

`OnePoint.invCoe : ℂ → OnePoint ℂ` sends `0` to `∞` and each nonzero `w` to the finite point
`↑(w⁻¹)` (`OnePoint.invCoe_zero`, `OnePoint.invCoe_of_ne_zero`). It is the reciprocal affine
coordinate of the Riemann sphere, the inverse of its chart at `∞`. This module only defines it, so
that the manifold structure of the Riemann sphere and other developments using this coordinate
share one definition without importing each other.
-/

@[expose] public section

namespace OnePoint

/-- The map `ℂ → OnePoint ℂ` sending `0` to `∞` and each nonzero `w` to `↑(w⁻¹)`. -/
noncomputable def invCoe (w : ℂ) : OnePoint ℂ :=
  if w = 0 then OnePoint.infty else ((w⁻¹ : ℂ) : OnePoint ℂ)

/-- `invCoe` sends `0` to `∞`. -/
@[simp]
theorem invCoe_zero : invCoe 0 = OnePoint.infty := ite_eq_left rfl

/-- `invCoe` sends `w ≠ 0` to `↑w⁻¹`. -/
theorem invCoe_of_ne_zero {w : ℂ} (hw : w ≠ 0) : invCoe w = ((w⁻¹ : ℂ) : OnePoint ℂ) :=
  ite_eq_right hw

end OnePoint
