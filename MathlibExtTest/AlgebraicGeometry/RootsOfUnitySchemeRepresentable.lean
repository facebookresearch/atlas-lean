/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.RootsOfUnitySchemeRepresentable

/-! Tests for `MathlibExt.AlgebraicGeometry.RootsOfUnitySchemeRepresentable`. -/

open AlgebraicGeometry CategoryTheory MathlibExt.AlgebraicGeometry.RootsOfUnityScheme

namespace RootsOfUnitySchemeRepresentableTest

#check @rootsOfUnityFunctor
#check @representableBy
#check @homEquivRootsOfUnity
#check @commGrpObj

variable (X : Scheme.{0})

/-- For `l = 2`, an `X`-morphism to `μ₂` is a square root of unity on its source. -/
noncomputable example (U : Over X) : (U ⟶ rootsOfUnityOver X 2) ≃ rootsOfUnity 2 Γ(U.left, ⊤) :=
  homEquivRootsOfUnity X 2 U

/-- The root of unity of a morphism is the pullback of the coordinate. -/
example (U : Over X) (φ : U ⟶ rootsOfUnityOver X 3) :
    ((homEquivRootsOfUnity X 3 U φ : Γ(U.left, ⊤)ˣ) : Γ(U.left, ⊤)) =
      φ.left.appTop.hom (coordinate X 3) :=
  homEquivRootsOfUnity_apply_coe X 3 U φ

/-- `μ₅` over `X` is a commutative group object in `X`-schemes. -/
noncomputable example : CommGrpObj (rootsOfUnityOver X 5) := inferInstance

/-- The `X`-morphism built from a section `ζ` with `ζ ^ l = 1` pulls the coordinate back to `ζ`. -/
example (l : ℕ) (U : Over X) (ζ : Γ(U.left, ⊤)) (hζ : ζ ^ l = 1) :
    (homOfRootOfUnity U ζ hζ).left.appTop.hom (coordinate X l) = ζ :=
  homOfRootOfUnity_coordinate U ζ hζ

end RootsOfUnitySchemeRepresentableTest
