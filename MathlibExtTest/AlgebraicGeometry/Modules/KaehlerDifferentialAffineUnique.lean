/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Modules.KaehlerDifferentialAffineUnique

/-! Tests for `MathlibExt.AlgebraicGeometry.Modules.KaehlerDifferentialAffineUnique`. -/

namespace KaehlerDifferentialAffineUniqueTest

open AlgebraicGeometry CategoryTheory Opposite

#check @Scheme.Hom.existsUnique_kaehlerAffineOpenEquiv

/-- Two such isomorphisms agree. -/
example {R : Type} [CommRing R] {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U)
    (f : X ⟶ Spec (CommRingCat.of R))
    (e e' : f.kaehler.presheaf.obj (op U) ≃ₗ[Γ(X, U)]
      CommRingCat.KaehlerDifferential (f.constToPresheaf.app (op U)))
    (he : ∀ s, e (f.kaehlerDerivation.d s) = CommRingCat.KaehlerDifferential.d s)
    (he' : ∀ s, e' (f.kaehlerDerivation.d s) = CommRingCat.KaehlerDifferential.d s) : e = e' :=
  (Scheme.Hom.existsUnique_kaehlerAffineOpenEquiv hU f).unique he he'

end KaehlerDifferentialAffineUniqueTest
