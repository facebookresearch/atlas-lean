/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.PlanarWeierstrassModelOfBaseChange
public import Mathlib.NumberTheory.Padics.PadicIntegers

/-! Tests for `MathlibExt.AlgebraicGeometry.EllipticCurve.PlanarWeierstrassModelOfBaseChange`. -/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace PlanarWeierstrassModelOfBaseChangeTest

#check @WeierstrassCurve.PlanarWeierstrassModel.ofBaseChange
#check @WeierstrassCurve.PlanarWeierstrassModel.ofBaseChange_W

variable (p : ℕ) [Fact p.Prime]

/-- The integral Weierstrass equation `y² + y = x³ - x` over `ℤ_[p]`. -/
noncomputable abbrev W : WeierstrassCurve ℤ_[p] := ⟨0, 0, 1, -1, 0⟩

/-- Its base change to `ℚ_[p]` has discriminant `37`. -/
theorem baseChange_Δ : ((W p).baseChange ℚ_[p]).Δ = 37 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  norm_num

instance : ((W p).baseChange ℚ_[p]).IsElliptic :=
  ⟨by rw [baseChange_Δ, isUnit_iff_ne_zero]; norm_num⟩

/-- A concrete planar integral Weierstrass model of `y² + y = x³ - x` over `ℤ_[p]`. -/
noncomputable example : ((W p).baseChange ℚ_[p]).PlanarWeierstrassModel ℤ_[p] :=
  WeierstrassCurve.PlanarWeierstrassModel.ofBaseChange (W p)

example : (WeierstrassCurve.PlanarWeierstrassModel.ofBaseChange (K := ℚ_[p]) (W p)).W = W p :=
  rfl

end PlanarWeierstrassModelOfBaseChangeTest
