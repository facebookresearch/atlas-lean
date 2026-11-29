/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.WeierstrassModelHomProper

/-! Tests for `MathlibExt.AlgebraicGeometry.EllipticCurve.WeierstrassModelHomProper`. -/

open AlgebraicGeometry CategoryTheory

namespace WeierstrassModelHomProperTest

#check @WeierstrassCurve.WeierstrassModel.isProper_hom
#check @WeierstrassCurve.WeierstrassModel.surjective_hom

variable {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] {E : WeierstrassCurve K} [E.IsElliptic] (M M' M'' : E.WeierstrassModel R)

/-- The instances apply to the identity morphism of a model. -/
example : IsProper (WeierstrassCurve.WeierstrassModel.Hom.hom (𝟙 M)) := inferInstance

example : Surjective (WeierstrassCurve.WeierstrassModel.Hom.hom (𝟙 M)) := inferInstance

/-- The underlying map of points of a morphism of models is surjective. -/
example (φ : M' ⟶ M) : Function.Surjective (WeierstrassCurve.WeierstrassModel.Hom.hom φ) :=
  (WeierstrassCurve.WeierstrassModel.Hom.hom φ).surjective

/-- The underlying map of points of a morphism of models is closed. -/
example (φ : M' ⟶ M) : IsClosedMap (WeierstrassCurve.WeierstrassModel.Hom.hom φ) :=
  (WeierstrassCurve.WeierstrassModel.Hom.hom φ).isClosedMap

/-- The instances apply to composites. -/
example (φ : M'' ⟶ M') (ψ : M' ⟶ M) :
    IsProper (WeierstrassCurve.WeierstrassModel.Hom.hom (φ ≫ ψ)) ∧
      Surjective (WeierstrassCurve.WeierstrassModel.Hom.hom (φ ≫ ψ)) :=
  ⟨inferInstance, inferInstance⟩

end WeierstrassModelHomProperTest
