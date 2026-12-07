/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Modules.KaehlerDifferentialRestrictUnique

/-! Tests for `MathlibExt.AlgebraicGeometry.Modules.KaehlerDifferentialRestrictUnique`. -/

namespace KaehlerDifferentialRestrictUniqueTest

open AlgebraicGeometry CategoryTheory

#check @Scheme.Hom.existsUnique_kaehlerRestrictIso

/-- The case of an open subscheme. -/
example {R : Type} [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) (U : X.Opens) :
    Nonempty (f.kaehler.restrict U.ι ≅ (U.ι ≫ f).kaehler) :=
  ⟨(f.existsUnique_kaehlerRestrictIso U.ι).exists.choose⟩

/-- The case of an isomorphism of schemes. -/
example {R : Type} [CommRing R] {X Y : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) (φ : Y ≅ X) :
    Nonempty (f.kaehler.restrict φ.hom ≅ (φ.hom ≫ f).kaehler) :=
  ⟨(f.existsUnique_kaehlerRestrictIso φ.hom).exists.choose⟩

end KaehlerDifferentialRestrictUniqueTest
