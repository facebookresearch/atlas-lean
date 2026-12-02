/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.WeierstrassModelHomUnique

/-! Tests for `MathlibExt.AlgebraicGeometry.EllipticCurve.WeierstrassModelHomUnique`. -/

open AlgebraicGeometry CategoryTheory

namespace WeierstrassModelHomUniqueTest

#check @WeierstrassCurve.WeierstrassModel.subsingleton_hom

variable {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] {E : WeierstrassCurve K} [E.IsElliptic] (M M' : E.WeierstrassModel R)

/-- Every endomorphism of a Weierstrass model is the identity. -/
example (φ : M ⟶ M) : φ = 𝟙 M := Subsingleton.elim _ _

/-- The underlying morphism of an endomorphism is the identity of the total space. -/
example (φ : M ⟶ M) : WeierstrassCurve.WeierstrassModel.Hom.hom φ = 𝟙 M.𝒲 := by
  rw [Subsingleton.elim φ (𝟙 M), WeierstrassCurve.WeierstrassModel.id_hom]

/-- Isomorphic Weierstrass models are uniquely isomorphic. -/
example (e e' : M ≅ M') : e = e' := Iso.ext (Subsingleton.elim _ _)

/-- Morphisms back and forth between two models are mutually inverse. -/
example (φ : M ⟶ M') (ψ : M' ⟶ M) : φ ≫ ψ = 𝟙 M ∧ ψ ≫ φ = 𝟙 M' :=
  ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- The total space of a Weierstrass model is reduced. -/
example : IsReduced M.𝒲 := inferInstance

end WeierstrassModelHomUniqueTest
