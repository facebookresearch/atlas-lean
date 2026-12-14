/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedScalarFramePoint

/-! Tests for `classical_scalar_frame_point`. -/

open CategoryTheory Opposite
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open scoped Simplicial

noncomputable section

/-- Every frame of the scalar category of `ℤ` has a point. -/
example (R : DGFrame ℤ (oppositeCategory (scalarCategory ℤ))) : ScalarFramePoint R :=
  classical_scalar_frame_point ℤ R

/-- The chosen point is an object of the degree-zero category of the frame. -/
example (k : Type) [CommRing k] (R : DGFrame k (oppositeCategory (scalarCategory k))) :
    R.diagram.obj ⦋0⦌ :=
  (classical_scalar_frame_point k R).point

end
